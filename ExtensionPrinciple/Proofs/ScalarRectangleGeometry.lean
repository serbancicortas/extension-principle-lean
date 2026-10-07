import ExtensionPrinciple.Proofs.ScalarWedgeGeometry
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity

/-! Actual off-axis rectangle certification for the P04 width bootstrap.
Latest TeX 575–588 and 665–677. Radius estimates are proved from the primitive
radial equation; the conditional width will be chosen internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem selectedRectangle_offAxis_geometry
    {ui u vstar η ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (hη : 0 ≤ η) (hWidth : Λ * η ≤ F.r u vstar / 2) :
    u < vstar - η ∧ ∀ s ∈ Set.Icc ui u, ∀ w ∈ Set.Icc (vstar - η) vstar,
      (s,w) ∈ (originalTriangle ui).offAxis ∧ F.r s vstar / 2 ≤ F.r s w := by
  have hu0 : u < 0 := lt_of_lt_of_le huvstar hvstar
  have hpStar : (u,vstar) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u,vstar)).mpr ⟨hui,huvstar,hvstar⟩
  have hRpos : 0 < F.r u vstar := hSource.2.1.2.2.2.2 _ hpStar
  have hFTC := radius_eq_integral_lambda_from_axis hSource hui hu0 huvstar.le hvstar
  have hLambdaCont : ContinuousOn (F.lambda u) (Set.Icc u vstar) :=
    (source_lambda_continuousOn_vSegment hSource hui hu0).mono
      (Set.Icc_subset_Icc le_rfl hvstar)
  have hUpper : ∀ w ∈ Set.Icc u vstar, F.lambda u w ≤ Λ := by
    intro w hw
    exact (hG.2.2.2.1 (u,w) ((originalTriangle_mem_iff ui (u,w)).mpr
      ⟨hui,hw.1,hu0,hw.2.trans hvstar⟩)).2.1
  have hInt := intervalIntegral.integral_mono_on huvstar.le
    (hLambdaCont.intervalIntegrable_of_Icc huvstar.le)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Λ) volume u vstar) hUpper
  have hRupper : F.r u vstar ≤ Λ * (vstar-u) := by
    rw [← hFTC] at hInt
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hInt
  have hLeft : u < vstar - η := by
    have hPositiveGap : 0 < Λ * (vstar-u-η) := by nlinarith
    have hGap : 0 < vstar-u-η := (mul_pos_iff_of_pos_left hG.2.1).mp hPositiveGap
    linarith
  refine ⟨hLeft, ?_⟩
  have hIncoming := source_radius_incoming_strictAntiOn_domain hSource
    le_rfl hui huvstar.le hvstar hu0
  intro s hs w hw
  have hRowRadius : F.r u vstar ≤ F.r s vstar :=
    hIncoming.antitoneOn hs ⟨hui,le_rfl⟩ hs.2
  have hRowWidth : Λ * (vstar-w) ≤ F.r s vstar / 2 := by
    have hDistance : vstar-w ≤ η := by linarith [hw.1]
    have hScaled := mul_le_mul_of_nonneg_left hDistance hG.2.1.le
    linarith
  have hW := selectedWedge_radius_geometry hSource hG hs.1
    (lt_of_le_of_lt hs.2 huvstar) hvstar
    (hui.trans (hLeft.le.trans hw.1)) hw.2 hRowWidth
  exact ⟨hW.1,hW.2.1⟩

end ExtensionPrinciple.Proofs
