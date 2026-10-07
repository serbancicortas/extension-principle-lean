import ExtensionPrinciple.Proofs.LapseIdentities

/-! P04 outgoing calculus for the incoming log-lambda coefficient.
Latest TeX 606–630 uses its transverse difference. The derivative below is
an internal consequence of the explicit reduced laws, not an imported BV law.
It avoids differentiating lambda in v or normalized nu in u. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Outgoing derivative of mu*nu/((1-mu)*r), derived from the source equations. -/
theorem logLambdaUCoefficient_vLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt
      (fun v => mu F p.1 v * F.nu p.1 v / ((1 - mu F p.1 v) * F.r p.1 v))
      (F.nu p.1 p.2 * ((F.theta p.1 p.2)^2 / F.lambda p.1 p.2 -
        2 * mu F p.1 p.2 * F.lambda p.1 p.2) /
        ((1 - mu F p.1 p.2) * (F.r p.1 p.2)^2)) (D.vSlice p.1) p.2 := by
  have hSigns := hSource.2.2.1 p hp.1
  have hR : 0 < F.r p.1 p.2 := hSource.2.1.2.2.2.2 p hp
  have hMargin : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hSigns.2.2.2
  have hMu := mu_vLaw_from_source_on_domain hSource hp
  have hNu := hSource.2.2.2.2.2.2.2.2.1 p hp
  have hRadius := hSource.2.2.2.2.1 p hp.1
  have hH := (hMu.div (hMu.const_sub 1) (ne_of_gt hMargin)).mul
    (hNu.div hRadius (ne_of_gt hR))
  convert hH using 1
  · funext v
    exact (div_mul_div_comm _ _ _ _).symm
  · dsimp [focusingCoefficient]
    field_simp [ne_of_gt hR, ne_of_gt hSigns.1, ne_of_gt hMargin]
    ring

end ExtensionPrinciple.Proofs
