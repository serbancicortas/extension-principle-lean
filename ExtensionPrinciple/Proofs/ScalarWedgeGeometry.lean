import ExtensionPrinciple.Proofs.PointwiseGeometry

/-! Geometry of the selected wedge used in the lapse comparison.
Source: latest TeX lines 525–552. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- In the selected wedge, the incoming and outgoing labels are ordered and
its radius remains between half the terminal radius and the terminal radius. -/
theorem selectedWedge_radius_geometry
    {ui u vstar v ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (huiv : ui ≤ v) (hvvstar : v ≤ vstar)
    (hWidth : Λ * (vstar - v) ≤ F.r u vstar / 2) :
    (u, v) ∈ (originalTriangle ui).offAxis ∧
      F.r u vstar / 2 ≤ F.r u v ∧ F.r u v ≤ F.r u vstar := by
  have hSourceOriginal := hSource
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  have hv0 : v ≤ 0 := hvvstar.trans hvstar
  have hOffTerminal : (u, vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, vstar)).mpr ⟨hui, huvstar, hvstar⟩
  rcases hSource with ⟨_, hCentre, _, _⟩
  have hRadiusTerminalPos : 0 < F.r u vstar := hCentre.2.2.2.2 _ hOffTerminal
  have hRadiusIntegral : F.r u vstar = ∫ w in u..vstar, F.lambda u w :=
    radius_eq_integral_lambda_from_axis hSourceOriginal hui hu0 huvstar.le hvstar
  have hLambdaContinuous := source_lambda_continuousOn_vSegment hSourceOriginal hui hu0
  have hTerminalSubset : Set.Icc u vstar ⊆ Set.Icc u 0 :=
    Set.Icc_subset_Icc le_rfl hvstar
  have hTerminalContinuous : ContinuousOn (F.lambda u) (Set.Icc u vstar) :=
    hLambdaContinuous.mono hTerminalSubset
  have hTerminalIntegrable : IntervalIntegrable (F.lambda u)
      volume u vstar := hTerminalContinuous.intervalIntegrable_of_Icc huvstar.le
  have hTerminalUpper : ∀ w ∈ Set.Icc u vstar, F.lambda u w ≤ Λ := by
    intro w hw
    have hp : (u, w) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (u, w)).mpr
        ⟨hui, hw.1, hu0, hw.2.trans hvstar⟩
    exact (hG.2.2.2.1 (u, w) hp).2.1
  have hTerminalIntegralUpper := intervalIntegral.integral_mono_on huvstar.le
    hTerminalIntegrable
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Λ) volume u vstar)
    hTerminalUpper
  have hTerminalRadiusUpper : F.r u vstar ≤ Λ * (vstar - u) := by
    rw [← hRadiusIntegral] at hTerminalIntegralUpper
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      hTerminalIntegralUpper
  have hUV : u < v := by
    by_contra hnot
    have hvu : v ≤ u := le_of_not_gt hnot
    have hDistance : vstar - u ≤ vstar - v := by linarith
    have hCompare : Λ * (vstar - u) ≤ Λ * (vstar - v) :=
      mul_le_mul_of_nonneg_left hDistance hG.2.1.le
    have hImpossible : F.r u vstar ≤ F.r u vstar / 2 :=
      hTerminalRadiusUpper.trans (hCompare.trans hWidth)
    linarith
  have hOff : (u, v) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui, hUV, hv0⟩
  have hSegment : Set.Icc v vstar ⊆ Set.Icc u 0 :=
    Set.Icc_subset_Icc hUV.le hvstar
  have hSegmentContinuous : ContinuousOn (F.lambda u) (Set.Icc v vstar) :=
    hLambdaContinuous.mono hSegment
  have hSegmentIntegrable : IntervalIntegrable (F.lambda u) volume v vstar :=
    hSegmentContinuous.intervalIntegrable_of_Icc hvvstar
  have hSegmentLower : ∀ w ∈ Set.Icc v vstar, 0 ≤ F.lambda u w := by
    intro w hw
    have hp : (u, w) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (u, w)).mpr
        ⟨hui, (hUV.le.trans hw.1), hu0, hw.2.trans hvstar⟩
    exact hG.1.le.trans (hG.2.2.2.1 (u, w) hp).1
  have hSegmentUpper : ∀ w ∈ Set.Icc v vstar, F.lambda u w ≤ Λ := by
    intro w hw
    have hp : (u, w) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (u, w)).mpr
        ⟨hui, hUV.le.trans hw.1, hu0, hw.2.trans hvstar⟩
    exact (hG.2.2.2.1 (u, w) hp).2.1
  have hIntegralNonneg' := intervalIntegral.integral_mono_on hvvstar
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume v vstar)
    hSegmentIntegrable hSegmentLower
  have hIntegralNonneg : 0 ≤ ∫ w in v..vstar, F.lambda u w := by
    simpa using hIntegralNonneg'
  have hIntegralUpper' := intervalIntegral.integral_mono_on hvvstar
    hSegmentIntegrable
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Λ) volume v vstar)
    hSegmentUpper
  have hIntegralUpper : (∫ w in v..vstar, F.lambda u w) ≤ Λ * (vstar - v) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      hIntegralUpper'
  have hRadiusDifference := radius_v_integral hSourceOriginal hui hu0 hUV.le hvvstar hvstar
  refine ⟨hOff, ?_, ?_⟩
  · linarith [hRadiusDifference, hIntegralUpper, hWidth]
  · linarith [hRadiusDifference, hIntegralNonneg]

end ExtensionPrinciple.Proofs
