import ExtensionPrinciple.Proofs.CylinderBoundaryInterior
import ExtensionPrinciple.Proofs.CylinderTraceContinuity
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Closed-interval cylinder regularity, latest TeX 487–492.
Endpoint derivatives follow by continuous extension of the internally proved
interior derivative. No boundary differentiability is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology
open scoped ContDiff

theorem radiusCylinder_boundary_hasDerivWithinAt {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) {u : ℝ}
    (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt C.boundary
      (-F.nu u (C.boundary u) / F.lambda u (C.boundary u))
      (Set.Icc C.a0 C.a1) u := by
  let g : ℝ → ℝ := fun x => -F.nu x (C.boundary x) / F.lambda x (C.boundary x)
  let G : ℝ → ℝ →L[ℝ] ℝ := fun x => ContinuousLinearMap.toSpanSingleton ℝ (g x)
  have hClosure : closure (Set.Ioo C.a0 C.a1) = Set.Icc C.a0 C.a1 :=
    closure_Ioo hC.1.ne
  have hCont := radiusCylinder_boundary_continuousOn hSource hC
  have hg := radiusCylinder_lapseRatio_continuousOn hSource hC
  have hG : ContinuousOn G (Set.Icc C.a0 C.a1) :=
    Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hg
  have hDiff : DifferentiableOn ℝ C.boundary (Set.Ioo C.a0 C.a1) := by
    intro x hx
    exact (radiusCylinder_boundary_hasDerivAt_interior hSource hC hx).differentiableAt.differentiableWithinAt
  have hContinuous : ∀ x ∈ closure (Set.Ioo C.a0 C.a1),
      ContinuousWithinAt C.boundary (Set.Ioo C.a0 C.a1) x := by
    intro x hx
    rw [hClosure] at hx
    exact (hCont x hx).mono Set.Ioo_subset_Icc_self
  have hLimit : Tendsto (fun x => fderiv ℝ C.boundary x)
      (𝓝[Set.Ioo C.a0 C.a1] u) (𝓝 (G u)) := by
    have hEq : (fun x => fderiv ℝ C.boundary x) =ᶠ[𝓝[Set.Ioo C.a0 C.a1] u] G := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (radiusCylinder_boundary_hasDerivAt_interior hSource hC hx).hasFDerivAt.fderiv
    rw [tendsto_congr' hEq]
    exact (hG u hu).mono Set.Ioo_subset_Icc_self
  have hWithin := hasFDerivWithinAt_closure_of_tendsto_fderiv hDiff
    (convex_Ioo C.a0 C.a1) isOpen_Ioo hContinuous hLimit
  rw [hClosure] at hWithin
  simpa [G, g, ContinuousLinearMap.toSpanSingleton_apply] using hWithin.hasDerivWithinAt

theorem radiusCylinder_boundary_contDiffOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ContDiffOn ℝ 1 C.boundary (Set.Icc C.a0 C.a1) := by
  have hUnique := uniqueDiffOn_Icc hC.1
  have hidx : (0 : ℕ∞ω) + 1 = 1 := by norm_num
  rw [← hidx, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hUnique]
  refine ⟨?_, ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ
    (-F.nu x (C.boundary x) / F.lambda x (C.boundary x)), ?_, ?_⟩⟩
  · intro h
    norm_num at h
  · apply contDiffOn_zero.mpr
    exact Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
      (radiusCylinder_lapseRatio_continuousOn hSource hC)
  · intro x hx
    exact (radiusCylinder_boundary_hasDerivWithinAt hSource hC hx).hasFDerivWithinAt

end ExtensionPrinciple.Proofs
