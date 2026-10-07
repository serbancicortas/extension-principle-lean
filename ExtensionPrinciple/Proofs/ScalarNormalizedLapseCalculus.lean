import ExtensionPrinciple.Proofs.LapseIdentities

/-! P04 radial derivative of the normalized lapse/margin ratio.
Latest TeX606–616; derived internally from the reduced source equations. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The normalized lapse divided by the mass margin has a nonnegative outgoing
source derivative. The reference value is on the certified actual domain. -/
theorem normalizedNuMargin_vLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point} (hp : p ∈ D.offAxis)
    {vstar : ℝ} (hpStar : (p.1, vstar) ∈ D.points) :
    HasDerivWithinAt
      (fun v => (F.nu p.1 v / F.nu p.1 vstar) / (1 - mu F p.1 v))
      ((F.nu p.1 p.2 / F.nu p.1 vstar) * (F.theta p.1 p.2)^2 /
        (F.lambda p.1 p.2 * F.r p.1 p.2 * (1 - mu F p.1 p.2)))
      (D.vSlice p.1) p.2 := by
  have hSigns := hSource.2.2.1 p hp.1
  have hR : 0 < F.r p.1 p.2 := hSource.2.1.2.2.2.2 p hp
  have hMargin : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hSigns.2.2.2
  have hNuStar : F.nu p.1 vstar < 0 := (hSource.2.2.1 _ hpStar).2.1
  have hMu := mu_vLaw_from_source_on_domain hSource hp
  have hNu := hSource.2.2.2.2.2.2.2.2.1 p hp
  have hQ := (hNu.div_const (F.nu p.1 vstar)).div
    (hMu.const_sub 1) (ne_of_gt hMargin)
  convert hQ using 1
  dsimp [focusingCoefficient]
  field_simp [ne_of_gt hR, ne_of_gt hSigns.1, ne_of_gt hMargin, ne_of_lt hNuStar]
  ring

end ExtensionPrinciple.Proofs
