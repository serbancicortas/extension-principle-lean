import ExtensionPrinciple.Proofs.BoundaryInverseDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! P07 endpoint bridge for the actual entry inverse, latest TeX824–850.
Interior inverse derivatives extend by continuity; no boundary derivative is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology
open scoped ContDiff

private theorem entry_inverse_slope_continuousOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ContinuousOn (fun v => F.lambda (radiusCylinderBoundaryInverse C v) v /
      (-F.nu (radiusCylinderBoundaryInverse C v) v))
      (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) := by
  have hInv := radiusCylinder_boundaryInverse_continuousOn hSource hC
  have hData := radiusCylinder_boundary_label_inverse hSource hC
  have hMap := hData.2.2.1
  have hRight := hData.2.2.2.2
  have hCurve : ContinuousOn (fun v => (radiusCylinderBoundaryInverse C v,v))
      (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) := hInv.prodMk continuousOn_id
  have hPoints : ∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      (radiusCylinderBoundaryInverse C v,v) ∈ D.points := by
    intro v hv
    have hp := (hC.2.2 _ (hMap v hv)).1.1
    simpa only [hRight v hv] using hp
  have hLambda := hSource.1.1.continuousOn.comp hCurve hPoints
  have hNu := hSource.1.2.1.continuousOn.comp hCurve hPoints
  exact hLambda.div hNu.neg (fun v hv => ne_of_gt
    (neg_pos.mpr (hSource.2.2.1 _ (hPoints v hv)).2.1))

/-- Endpoint-inclusive inverse derivative and C1 regularity on the certified image. -/
theorem radiusCylinder_boundaryInverse_calculus {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    (∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      HasDerivWithinAt (radiusCylinderBoundaryInverse C)
        (F.lambda (radiusCylinderBoundaryInverse C v) v /
          (-F.nu (radiusCylinderBoundaryInverse C v) v))
        (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) v) ∧
    ContDiffOn ℝ 1 (radiusCylinderBoundaryInverse C)
      (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) := by
  let a := C.boundary C.a0
  let b := C.boundary C.a1
  let g := fun v => F.lambda (radiusCylinderBoundaryInverse C v) v /
    (-F.nu (radiusCylinderBoundaryInverse C v) v)
  let G := fun v => ContinuousLinearMap.toSpanSingleton ℝ (g v)
  have hStrict := (radiusCylinder_boundary_label_inverse hSource hC).1
  have hab : a < b := hStrict ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1
  have hClosure : closure (Set.Ioo a b) = Set.Icc a b := closure_Ioo hab.ne
  have hCont := radiusCylinder_boundaryInverse_continuousOn hSource hC
  have hg := entry_inverse_slope_continuousOn hSource hC
  have hG : ContinuousOn G (Set.Icc a b) :=
    Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hg
  have hDiff : DifferentiableOn ℝ (radiusCylinderBoundaryInverse C) (Set.Ioo a b) := by
    intro v hv
    exact (radiusCylinder_boundaryInverse_hasDerivAt_interior hSource hC hv).2.differentiableAt.differentiableWithinAt
  have hContinuous : ∀ v ∈ closure (Set.Ioo a b),
      ContinuousWithinAt (radiusCylinderBoundaryInverse C) (Set.Ioo a b) v := by
    intro v hv
    rw [hClosure] at hv
    exact (hCont v hv).mono Set.Ioo_subset_Icc_self
  have hDerivative : ∀ v ∈ Set.Icc a b,
      HasDerivWithinAt (radiusCylinderBoundaryInverse C) (g v) (Set.Icc a b) v := by
    intro v hv
    have hLimit : Tendsto (fun x => fderiv ℝ (radiusCylinderBoundaryInverse C) x)
        (𝓝[Set.Ioo a b] v) (𝓝 (G v)) := by
      have hEq : (fun x => fderiv ℝ (radiusCylinderBoundaryInverse C) x)
          =ᶠ[𝓝[Set.Ioo a b] v] G := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (radiusCylinder_boundaryInverse_hasDerivAt_interior hSource hC hx).2.hasFDerivAt.fderiv
      rw [tendsto_congr' hEq]
      exact (hG v hv).mono Set.Ioo_subset_Icc_self
    have hWithin := hasFDerivWithinAt_closure_of_tendsto_fderiv hDiff
      (convex_Ioo a b) isOpen_Ioo hContinuous hLimit
    rw [hClosure] at hWithin
    simpa [G, ContinuousLinearMap.toSpanSingleton_apply] using hWithin.hasDerivWithinAt
  refine ⟨hDerivative, ?_⟩
  have hidx : (0 : ℕ∞ω)+1 = 1 := by norm_num
  rw [←hidx, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    (uniqueDiffOn_Icc hab)]
  refine ⟨?_, ⟨G,contDiffOn_zero.mpr hG,?_⟩⟩
  · intro h
    norm_num at h
  · intro v hv
    exact (hDerivative v hv).hasFDerivWithinAt

/-- Incoming time has positive source lambda derivative through both endpoints,
and is C2 on the actual closed entry interval. -/
theorem radiusCylinder_incomingTime_calculus {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    (∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      HasDerivWithinAt (radiusCylinderIncomingTime F C)
        (F.lambda (radiusCylinderBoundaryInverse C v) v)
        (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) v) ∧
    ContDiffOn ℝ 2 (radiusCylinderIncomingTime F C)
      (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) := by
  have hInv := radiusCylinder_boundaryInverse_calculus hSource hC
  have hData := radiusCylinder_boundary_label_inverse hSource hC
  have hMap := hData.2.2.1
  have hRight := hData.2.2.2.2
  have hPoints : ∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      (radiusCylinderBoundaryInverse C v,v) ∈ D.points := by
    intro v hv
    have hp := (hC.2.2 _ (hMap v hv)).1.1
    simpa only [hRight v hv] using hp
  have hDerivative : ∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      HasDerivWithinAt (radiusCylinderIncomingTime F C)
        (F.lambda (radiusCylinderBoundaryInverse C v) v)
        (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) v := by
    intro v hv
    have hTime := (radiusCylinder_boundaryTime_calculus hSource hC).1 _ (hMap v hv)
    have hComp := hTime.comp v (hInv.1 v hv) hMap
    have hNu := (hSource.2.2.1 _ (hPoints v hv)).2.1
    convert hComp using 1
    · rfl
    · rw [hRight v hv]
      field_simp [ne_of_lt hNu]
  have hCurve : ContDiffOn ℝ 1 (fun v => (radiusCylinderBoundaryInverse C v,v))
      (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) := hInv.2.prodMk contDiffOn_id
  have hDensity := hSource.1.1.comp hCurve hPoints
  have hStrict := hData.1
  have hab : C.boundary C.a0 < C.boundary C.a1 :=
    hStrict ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1
  refine ⟨hDerivative,?_⟩
  have hidx : (1 : ℕ∞ω)+1 = 2 := by norm_num
  rw [←hidx, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1)
    (uniqueDiffOn_Icc hab)]
  refine ⟨?_, ⟨fun v => ContinuousLinearMap.toSpanSingleton ℝ
    (F.lambda (radiusCylinderBoundaryInverse C v) v), ?_, ?_⟩⟩
  · intro h
    norm_num at h
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff.comp_contDiffOn hDensity
  · intro v hv
    exact (hDerivative v hv).hasFDerivWithinAt

end ExtensionPrinciple.Proofs
