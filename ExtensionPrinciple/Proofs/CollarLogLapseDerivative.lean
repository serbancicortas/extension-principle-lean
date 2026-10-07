import ExtensionPrinciple.Proofs.ScalarNormalizedLapseCalculus

/-! Logarithmic normalized lapse/margin identity used in the collar proof,
latest TeX984–1000. Reuses P04's already proved normalized-ratio derivative.
The reference value is on the certified source domain, not an external trace. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The radial logarithmic law in the actual outgoing label parameter. -/
theorem source_normalizedNuMargin_log_vLaw {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point} (hp : p ∈ D.offAxis)
    {vstar : ℝ} (hpStar : (p.1,vstar) ∈ D.points) :
    HasDerivWithinAt
      (fun v => Real.log ((F.nu p.1 v/F.nu p.1 vstar)/(1-mu F p.1 v)))
      (F.lambda p.1 p.2*(scalarRatio F p.1 p.2)^2/F.r p.1 p.2)
      (D.vSlice p.1) p.2 := by
  have hSigns := hSource.2.2.1 p hp.1
  have hStar := (hSource.2.2.1 (p.1,vstar) hpStar).2.1
  have hMargin : 0 < 1-mu F p.1 p.2 := sub_pos.mpr hSigns.2.2.2
  have hRatio : 0 < (F.nu p.1 p.2/F.nu p.1 vstar)/(1-mu F p.1 p.2) :=
    div_pos (div_pos_of_neg_of_neg hSigns.2.1 hStar) hMargin
  have hDerivative := (normalizedNuMargin_vLaw_on_domain hSource hp hpStar).log
    (ne_of_gt hRatio)
  apply hDerivative.congr_deriv
  have hR := hSource.2.1.2.2.2.2 p hp
  dsimp [scalarRatio]
  field_simp [ne_of_lt hSigns.2.1,ne_of_lt hStar,ne_of_gt hSigns.1,
    ne_of_gt hMargin,ne_of_gt hR]

end ExtensionPrinciple.Proofs
