import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import ExtensionPrinciple.Proofs.CollarTimePrimitive
import ExtensionPrinciple.Proofs.CollarLapseComparison
import ExtensionPrinciple.Proofs.ReducedIdentities
import ExtensionPrinciple.Proofs.BasicCalculus

/-! Incoming-ray time comparison in the collar, latest TeX 961–967 and
979–1004. The actual ray stays inside the supplied cylinder, and the local
gap propagates along it by the source incoming-radius monotonicity. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Filter Topology

/-- The elapsed outer-boundary time to an actual incoming-ray point is at
most the difference of the exact radial comparison primitive. -/
theorem source_radiusCylinder_incomingRay_time_bound
    {ui u : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hu : u ∈ Set.Icc C.a0 C.a1)
    (hp : (u,C.boundary C.a0) ∈
      Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2 * (Internal.boundaryTrace C F.m C.a0 +
        radiusCylinderIncomingFluxTotal F C) < F.r u (C.boundary C.a0)) :
    Internal.boundaryDuration F C C.a0 u ≤
      (C.radius + 2 * (Internal.boundaryTrace C F.m C.a0 +
        radiusCylinderIncomingFluxTotal F C) *
          Real.log (C.radius - 2 * (Internal.boundaryTrace C F.m C.a0 +
            radiusCylinderIncomingFluxTotal F C))) -
      (F.r u (C.boundary C.a0) +
        2 * (Internal.boundaryTrace C F.m C.a0 +
          radiusCylinderIncomingFluxTotal F C) *
          Real.log (F.r u (C.boundary C.a0) -
            2 * (Internal.boundaryTrace C F.m C.a0 +
              radiusCylinderIncomingFluxTotal F C))) := by
  let M : ℝ := Internal.boundaryTrace C F.m C.a0 + radiusCylinderIncomingFluxTotal F C
  let v₀ : ℝ := C.boundary C.a0
  have hu0 : u < 0 := (originalTriangle_mem_iff ui (u,v₀)).mp hp.1 |>.2.2.1
  have hStartBoundary := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords :=
    (originalTriangle_offAxis_mem_iff ui (C.a0,v₀)).mp hStartBoundary.1
  have hui : ui ≤ C.a0 := hStartCoords.1
  have hA0U : C.a0 ≤ u := hu.1
  have hU0 : u ≤ C.a1 := hu.2
  have hPointCoords := (originalTriangle_mem_iff ui (u,v₀)).mp hp.1
  have hULabel : u ≤ v₀ := hPointCoords.2.1
  have hv₀0 : v₀ ≤ 0 := hStartCoords.2.2
  have hStartRadius : F.r C.a0 v₀ = C.radius := hStartBoundary.2
  have hMassStart := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hMNonneg : 0 ≤ M := by simpa [M] using hMassStart.1.trans hMassStart.2
  have hGapU : 2 * M < F.r u v₀ := by simpa [M,v₀] using hGap
  have huStrict : u < v₀ := by
    by_contra h
    have hvu : v₀ ≤ u := le_of_not_gt h
    have heq : u = v₀ := le_antisymm hULabel hvu
    subst u
    have hAxis := (hSource.2.1.2.2.2.1 v₀ hp.1).1
    rw [hAxis] at hGapU
    nlinarith only [hGapU,hMNonneg]
  let I : Set ℝ := Set.Icc C.a0 u
  have hIncomingAnti := radius_incoming_strictAntiOn hSource hui hA0U hULabel hv₀0 hu0
  have hRayFacts : ∀ s ∈ I,
      (s,v₀) ∈ (originalTriangle ui).offAxis ∧
      (s,v₀) ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
      F.r u v₀ ≤ F.r s v₀ ∧ F.r s v₀ ≤ C.radius ∧
      2 * M < F.r s v₀ := by
    intro s hs
    have hsLower := hIncomingAnti.antitoneOn
      hs ⟨hA0U,le_rfl⟩ hs.2
    have hsUpper := hIncomingAnti.antitoneOn
      ⟨le_rfl,hA0U⟩ hs hs.1
    rw [hStartRadius] at hsUpper
    have hpS : (s,v₀) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (s,v₀)).mpr
        ⟨hui.trans hs.1,lt_of_le_of_lt hs.2 huStrict,hv₀0⟩
    have hsCylinder : (s,v₀) ∈ Internal.cylinderPoints
        (originalTriangle ui) F C := ⟨hpS.1,⟨hs.1,hs.2.trans hU0⟩,hsUpper⟩
    have hsGap : 2 * M < F.r s v₀ := hGapU.trans_le hsLower
    exact ⟨hpS,hsCylinder,hsLower,hsUpper,hsGap⟩

  have hRadiusContinuous : ContinuousOn (fun s => F.r s v₀) I :=
    source_radius_continuousOn_uSegment hSource hui hu0 hULabel hv₀0
  have hNuContinuous : ContinuousOn (fun s => F.nu s v₀) I :=
    source_nu_continuousOn_uSegment hSource hui hu0 hULabel hv₀0
  have hRadGap : ∀ s ∈ I, 0 < F.r s v₀ - 2 * M :=
    fun s hs => sub_pos.mpr (hRayFacts s hs).2.2.2.2
  have hRadiusPos : ∀ s ∈ I, 0 < F.r s v₀ :=
    fun s hs => by nlinarith only [hMNonneg,(hRayFacts s hs).2.2.2.2]
  let d : ℝ → ℝ := fun s => 1 - 2 * M / F.r s v₀
  have hDPos : ∀ s ∈ I, 0 < d s := by
    intro s hs
    dsimp [d]
    exact sub_pos.mpr ((div_lt_one (hRadiusPos s hs)).mpr
      (hRayFacts s hs).2.2.2.2)
  have hBoundaryDensityContinuous :
      ContinuousOn (fun s => -F.nu s (C.boundary s)) I := by
    have hTrace := radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
    exact hTrace.neg.mono (fun s hs => ⟨hs.1,hs.2.trans hU0⟩)
  have hModelDensityContinuous : ContinuousOn
      (fun s => -F.nu s v₀ / d s) I := by
    have hDContinuous : ContinuousOn d I := by
      dsimp [d]
      exact continuousOn_const.sub
        ((continuousOn_const (c := 2 * M)).div hRadiusContinuous
          (fun s hs => ne_of_gt (hRadiusPos s hs)))
    exact hNuContinuous.neg.div hDContinuous (fun s hs => ne_of_gt (hDPos s hs))

  have hPointwise : ∀ s ∈ I,
      -F.nu s (C.boundary s) ≤ -F.nu s v₀ / d s := by
    intro s hs
    have hSInterval : s ∈ Set.Icc C.a0 C.a1 := ⟨hs.1,hs.2.trans hU0⟩
    have hFace := hC.2.2 s hSInterval
    have hLapse := source_radiusCylinder_normalizedLapse_collar_bound hSource hC
      (hRayFacts s hs).2.1 (hRayFacts s hs).2.2.2.2
    have hSignsBoundary := hSource.2.2.1 (s,C.boundary s) hFace.1.1
    have hBoundaryPositive : 0 < -F.nu s (C.boundary s) :=
      neg_pos.mpr hSignsBoundary.2.1
    have hDtimes : d s * (-F.nu s (C.boundary s)) ≤ -F.nu s v₀ := by
      have h := (le_div_iff₀ hBoundaryPositive).mp hLapse.1
      simpa [d] using h
    exact (le_div_iff₀ (hDPos s hs)).2 (by nlinarith only [hDtimes])

  have hPointPos : ∀ s ∈ I, 2 * M < F.r s v₀ := fun s hs => (hRayFacts s hs).2.2.2.2
  let P : ℝ → ℝ := fun x => x + 2 * M * Real.log (x - 2 * M)
  let H : ℝ → ℝ := fun s => P (F.r s v₀)
  have hHContinuous : ContinuousOn H I := by
    have hLogContinuous : ContinuousOn (fun s => Real.log (F.r s v₀ - 2 * M)) I :=
      (hRadiusContinuous.sub continuousOn_const).log (fun s hs =>
        ne_of_gt (sub_pos.mpr (hPointPos s hs)))
    change ContinuousOn (fun s => F.r s v₀ + 2 * M * Real.log (F.r s v₀ - 2 * M)) I
    exact hRadiusContinuous.add (continuousOn_const.mul hLogContinuous)
  have hRhsContinuous : ContinuousOn (fun s => F.nu s v₀ / d s) I :=
    hNuContinuous.div (by
      have hDContinuous : ContinuousOn d I := by
        dsimp [d]
        exact continuousOn_const.sub
          ((continuousOn_const (c := 2 * M)).div hRadiusContinuous
            (fun s hs => ne_of_gt (hRadiusPos s hs)))
      exact hDContinuous) (fun s hs => ne_of_gt (hDPos s hs))
  have hHDerivative : ∀ s ∈ Set.Ioo C.a0 u,
      HasDerivAt H (F.nu s v₀ / d s) s := by
    intro s hs
    have hsI : s ∈ I := ⟨hs.1.le,hs.2.le⟩
    have hRay := hRayFacts s hsI
    have hSliceNhds : (originalTriangle ui).uSlice v₀ ∈ 𝓝 s := by
      apply Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
      intro y hy
      exact (originalTriangle_uSlice_mem_iff ui v₀ y hv₀0).mpr
        ⟨hui.trans hy.1.le,hy.2.le.trans hULabel,
          hy.2.trans hu0⟩
    rcases hSource.2.2.2 with ⟨hRadiusU,_,_,_,_,_,_,_,_,_⟩
    have hRadiusAt := (hRadiusU (s,v₀) hRay.1.1).hasDerivAt hSliceNhds
    have hPrimitiveAt := collarTimePrimitive_hasDerivAt (hPointPos s hsI)
    have hComp := hPrimitiveAt.comp s hRadiusAt
    have hCompH : HasDerivAt H
        ((F.r s v₀ / (F.r s v₀ - 2 * M)) * F.nu s v₀) s := by
      simpa only [H,P,Function.comp_def] using hComp
    have hCoeff :
        (F.r s v₀ / (F.r s v₀ - 2 * M)) * F.nu s v₀ =
          F.nu s v₀ / d s := by
      dsimp [d]
      field_simp [ne_of_gt (hRadiusPos s hsI),ne_of_gt (sub_pos.mpr (hPointPos s hsI))]
    rw [hCoeff] at hCompH
    exact hCompH
  have hRhsIntegrable : IntervalIntegrable (fun s => F.nu s v₀ / d s)
      volume C.a0 u := hRhsContinuous.intervalIntegrable_of_Icc hA0U
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hA0U hHContinuous hHDerivative hRhsIntegrable
  have hPrimitiveDifference : P C.radius - P (F.r u v₀) =
      ∫ s in C.a0..u, -F.nu s v₀ / d s := by
    have hStartH : H C.a0 = P C.radius := by simp [H,hStartRadius]
    have hEndH : H u = P (F.r u v₀) := rfl
    calc
      P C.radius - P (F.r u v₀) = -(H u - H C.a0) := by rw [hStartH,hEndH]; ring
      _ = -(∫ s in C.a0..u, F.nu s v₀ / d s) := (congrArg Neg.neg hFTC).symm
      _ = ∫ s in C.a0..u, -F.nu s v₀ / d s := by
        simp only [neg_div, intervalIntegral.integral_neg]

  have hBoundaryDurationEq : Internal.boundaryDuration F C C.a0 u =
      ∫ s in C.a0..u, -F.nu s (C.boundary s) := by
    have hTime := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
      ⟨le_rfl,hC.1.le⟩ hu hA0U
    rw [hTime]
    simp [radiusCylinderBoundaryTime]
  have hBoundaryIntegrable : IntervalIntegrable
      (fun s => -F.nu s (C.boundary s)) volume C.a0 u :=
    hBoundaryDensityContinuous.intervalIntegrable_of_Icc hA0U
  have hModelIntegrable : IntervalIntegrable
      (fun s => -F.nu s v₀ / d s) volume C.a0 u :=
    hModelDensityContinuous.intervalIntegrable_of_Icc hA0U
  have hTimeIntegralBound := intervalIntegral.integral_mono_on hA0U
    hBoundaryIntegrable hModelIntegrable hPointwise
  calc
    Internal.boundaryDuration F C C.a0 u =
        ∫ s in C.a0..u, -F.nu s (C.boundary s) := hBoundaryDurationEq
    _ ≤ ∫ s in C.a0..u, -F.nu s v₀ / d s := hTimeIntegralBound
    _ = P C.radius - P (F.r u v₀) := hPrimitiveDifference.symm
    _ = (C.radius + 2 * M * Real.log (C.radius - 2 * M)) -
        (F.r u v₀ + 2 * M * Real.log (F.r u v₀ - 2 * M)) := rfl
  
end ExtensionPrinciple.Proofs
