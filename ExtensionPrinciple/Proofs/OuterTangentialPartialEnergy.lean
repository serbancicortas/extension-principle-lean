import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! The outer diagonal partial-energy estimate, sourceTeX1476–1482 and
801–850,1137–1140. The diagonal derivative relation and all continuity and
integrability are derived from the source boundary laws. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The squared incoming-coordinate derivative on any outer-time subinterval
is controlled by twice the actual boundary observation. -/
theorem source_radiusCylinder_outer_diagonal_partial_energy
    {ui a b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder} (c : ℝ)
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (ha : a ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hb : b ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hab : a ≤ b) :
    (∫ s in a..b, (radiusCylinderChartShiftedScalarS F C c s s)^2) ≤
      2 * Internal.boundaryObservation F C c C.a0 C.a1 := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let I := Set.Icc 0 S
  let ψ : ℝ → ℝ := fun s => radiusCylinderChartShiftedScalarS F C c s s
  let β : ℝ → ℝ := radiusCylinderChartRadialBoundary F C c
  let G : ℝ → ℝ := radiusCylinderChartTangentialBoundary F C
  let H : ℝ → ℝ := radiusCylinderChartObservationDensity F C c
  have hChartTime := radiusCylinder_chart_boundary_normalization hSource hC
  have hSpos : 0 < S := by
    simpa only [S] using hChartTime.2.1
  have hSubset : Set.Icc a b ⊆ I :=
    Set.Icc_subset_Icc ha.1 hb.2
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hDiagonal : ∀ s ∈ I, ψ s = G s - β s := by
    intro s hs
    have hDiag := radiusCylinder_chart_sideways_boundary hSource hC c hs
    have hTangential := radiusCylinder_chartShiftedBoundary_hasDerivWithinAt
      hSource hC c hs
    have hSlopeEq :
        radiusCylinderChartShiftedScalarS F C c s s +
            radiusCylinderChartRadialBoundary F C c s =
          radiusCylinderChartTangentialBoundary F C s := by
      exact (uniqueDiffOn_Icc hSpos).uniqueDiffWithinAt hs |>.eq_deriv I
        hDiag.2.2 hTangential
    dsimp [ψ, G, β]
    linarith only [hSlopeEq]
  have hPsiContinuous : ContinuousOn ψ I := by
    have hContinuous := hFields.2.1.sub hFields.1
    apply hContinuous.congr
    intro s hs
    exact hDiagonal s hs
  have hPsiSub : ContinuousOn ψ (Set.Icc a b) := hPsiContinuous.mono hSubset
  have hDensitySub : ContinuousOn H (Set.Icc a b) := hFields.2.2.mono hSubset
  have hTwiceDensitySub : ContinuousOn (fun s => 2 * H s) (Set.Icc a b) :=
    continuousOn_const.mul hDensitySub
  have hPsiInt : IntervalIntegrable (fun s => ψ s ^ 2) volume a b :=
    (hPsiSub.pow 2).intervalIntegrable_of_Icc hab
  have hTwiceDensityInt : IntervalIntegrable (fun s => 2 * H s) volume a b :=
    hTwiceDensitySub.intervalIntegrable_of_Icc hab
  have hPointwise : ∀ s ∈ Set.Icc a b, ψ s ^ 2 ≤ 2 * H s := by
    intro s hs
    have hsI := hSubset hs
    rw [hDiagonal s hsI]
    have hDensityEq : H s = β s ^ 2 + G s ^ 2 := by
      rfl
    rw [hDensityEq]
    nlinarith [sq_nonneg (G s + β s)]
  have hCompare :
      (∫ s in a..b, ψ s ^ 2) ≤ ∫ s in a..b, 2 * H s :=
    intervalIntegral.integral_mono_on hab hPsiInt hTwiceDensityInt hPointwise
  have hCompareScaled :
      (∫ s in a..b, ψ s ^ 2) ≤ 2 * (∫ s in a..b, H s) := by
    simpa only [intervalIntegral.integral_const_mul] using hCompare

  have hD01 : IntervalIntegrable H volume 0 a :=
    (hFields.2.2.mono (Set.Icc_subset_Icc le_rfl ha.2)).intervalIntegrable_of_Icc ha.1
  have hDab : IntervalIntegrable H volume a b :=
    hDensitySub.intervalIntegrable_of_Icc hab
  have hD0b : IntervalIntegrable H volume 0 b :=
    (hFields.2.2.mono (Set.Icc_subset_Icc le_rfl hb.2)).intervalIntegrable_of_Icc hb.1
  have hDbS : IntervalIntegrable H volume b S :=
    (hFields.2.2.mono (Set.Icc_subset_Icc hb.1 le_rfl)).intervalIntegrable_of_Icc hb.2
  have hAdd01ab := intervalIntegral.integral_add_adjacent_intervals hD01 hDab
  have hAdd0bS := intervalIntegral.integral_add_adjacent_intervals
    hD0b hDbS
  have hD01Nonneg : 0 ≤ ∫ s in 0..a, H s :=
    intervalIntegral.integral_nonneg ha.1 (by
      intro s hs
      exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hDbSNonneg : 0 ≤ ∫ s in b..S, H s :=
    intervalIntegral.integral_nonneg hb.2 (by
      intro s hs
      exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hWhole := radiusCylinder_boundaryObservation_chart hSource hC c
  change (∫ s in 0..S, H s) =
    Internal.boundaryObservation F C c C.a0 C.a1 at hWhole
  have hPartial :
      (∫ s in a..b, H s) ≤ Internal.boundaryObservation F C c C.a0 C.a1 := by
    have hTotalDecomp :
        (∫ s in 0..S, H s) =
          (∫ s in 0..a, H s) + (∫ s in a..b, H s) + (∫ s in b..S, H s) := by
      linarith only [hAdd0bS, hAdd01ab]
    linarith only [hWhole, hTotalDecomp, hD01Nonneg, hDbSNonneg]
  exact hCompareScaled.trans (mul_le_mul_of_nonneg_left hPartial (by norm_num))

end ExtensionPrinciple.Proofs
