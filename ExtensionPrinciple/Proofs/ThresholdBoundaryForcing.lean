import ExtensionPrinciple.Proofs.ThresholdBoundaryIntegral
import ExtensionPrinciple.Proofs.ThresholdObservationEnergyBudget
import ExtensionPrinciple.Proofs.ThresholdIntegralCauchySchwarz
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! Source-facing lower bound for the shifted boundary forcing on the actual
stopped chart, latest TeX1120–1123. All energy and continuity input is derived
from the source boundary observation. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_chart_boundary_forcing_lower_bound
    {ui T : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) (c : ℝ)
    (hT : T ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    ∀ p ∈ sidewaysTimeTriangle T,
      radiusCylinderChartShiftedBoundary F C c 0 -
          Real.sqrt (2 * T * Internal.boundaryObservation F C c C.a0 C.a1) ≤
        radiusCylinderChartShiftedBoundary F C c p.1 -
          ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ := by
  let S := radiusCylinderBoundaryTime F C C.a1
  let R : ℝ → ℝ := radiusCylinderChartRadialBoundary F C c
  let G : ℝ → ℝ := radiusCylinderChartTangentialBoundary F C
  let P : ℝ → ℝ := radiusCylinderChartShiftedBoundary F C c
  have hFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hR : ContinuousOn R (Set.Icc 0 S) := by simpa [R, S] using hFields.1
  have hG : ContinuousOn G (Set.Icc 0 S) := by simpa [G, S] using hFields.2.1
  have hWhole := radiusCylinder_boundaryObservation_chart hSource hC c
  have hWholeEnergy :
      (∫ x in 0..S, (R x)^2 + (G x)^2) =
        Internal.boundaryObservation F C c C.a0 C.a1 := by
    calc
      (∫ x in 0..S, (R x)^2 + (G x)^2) =
          ∫ x in 0..S, radiusCylinderChartObservationDensity F C c x := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp [R, G, radiusCylinderChartObservationDensity,
          radiusCylinderChartRadialBoundary, radiusCylinderChartTangentialBoundary]
      _ = Internal.boundaryObservation F C c C.a0 C.a1 := by
        simpa [S] using hWhole
  have hTnonneg : 0 ≤ T := hT.1
  have hTS : T ≤ S := hT.2
  intro p hp
  rcases hp with ⟨ht, hts, hsT⟩
  have hs0 : 0 ≤ p.1 := ht.trans hts
  have hsS : p.1 ≤ S := hsT.trans hTS
  let A := ∫ x in 0..p.1, G x
  let B := ∫ x in p.2..p.1, R x
  let H := 2 * T * Internal.boundaryObservation F C c C.a0 C.a1
  have hRGT := interval_observation_component_budget hR hG ht hts hsS
  have hPairRaw := interval_pair_integral_sq_le
    (a := 0) (b := p.1) (c := p.2) (d := p.1) (T := T)
    (f := G) (g := fun x => -R x)
    hs0 hts (by linarith) (by linarith)
    (hG.mono (Set.Icc_subset_Icc le_rfl hsS))
    ((hR.mono (Set.Icc_subset_Icc ht hsS)).neg)
  have hPair : (A-B)^2 ≤
      2*T*((∫ x in 0..p.1, (G x)^2) + (∫ x in p.2..p.1, (R x)^2)) := by
    simpa [A, B, intervalIntegral.integral_neg, neg_sq, sub_eq_add_neg] using hPairRaw
  have hComponentBound :
      (∫ x in 0..p.1, (G x)^2) + (∫ x in p.2..p.1, (R x)^2) ≤
        Internal.boundaryObservation F C c C.a0 C.a1 := by
    calc
      _ ≤ ∫ x in 0..S, (R x)^2 + (G x)^2 := hRGT
      _ = Internal.boundaryObservation F C c C.a0 C.a1 := hWholeEnergy
  have hPairBound : (A-B)^2 ≤ H := by
    dsimp [H]
    exact hPair.trans (mul_le_mul_of_nonneg_left hComponentBound (by positivity))
  have hHnonneg : 0 ≤ H := le_trans (sq_nonneg (A-B)) hPairBound
  have hRootSq : Real.sqrt H ^ 2 = H := Real.sq_sqrt hHnonneg
  have hLower : -Real.sqrt H ≤ A-B := by
    nlinarith only [hPairBound, hRootSq, Real.sqrt_nonneg H]
  have hFTC := source_radiusCylinder_chart_shifted_boundary_integral
    hSource hC c ⟨hs0, hsS⟩
  change P p.1 - P 0 = A at hFTC
  change P 0 - Real.sqrt H ≤ P p.1 - B
  linarith

end ExtensionPrinciple.Proofs
