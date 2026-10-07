import ExtensionPrinciple.Proofs.WeightedAlphaNormalization

/-! P06: source integrating-factor cancellation, latest TeX729–755.
The square of lambda is an equivalent integrating factor for P/r, because
its logarithmic derivative is minus the blueshift density. BV52 stays input. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Multiplying P/r by lambda squared cancels the homogeneous transport term.
This is a derived identity, not a proof of the explicit BV52 input. -/
theorem source_lapseWeightedAlpha_hasDerivWithinAt {D : TriangleDomain}
    {F : NullFields} (hSource : Internal.SourceSolution D F)
    (hBV52 : WeightedAlphaDerivativeULaw D F)
    {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt
      (fun u => (F.lambda u p.2)^2 *
        (weightedAlphaDerivative D F u p.2 / F.r u p.2))
      ((F.lambda p.1 p.2)^2 * (-F.nu p.1 p.2) /
        ((1-mu F p.1 p.2) * (F.r p.1 p.2)^2) *
        scalarRatio F p.1 p.2 * ((scalarRatio F p.1 p.2)^2-3*mu F p.1 p.2))
      (D.uSlice p.2) p.1 := by
  have hY := source_weightedAlphaDerivative_div_radius_hasDerivWithinAt hSource hBV52 hp
  rcases hSource.2.2.2 with ⟨_,_,_,_,hLambdaU,_,_,_,_,_⟩
  have hLambda := hLambdaU p hp
  have hProduct := (hLambda.pow 2).mul hY
  apply hProduct.congr_deriv
  have hRadius := hSource.2.1.2.2.2.2 p hp
  have hOneMinus := sub_pos.mpr (hSource.2.2.1 p hp.1).2.2.2
  dsimp [blueshiftDensity,focusingCoefficient]
  field_simp [ne_of_gt hRadius,ne_of_gt hOneMinus] <;> ring

end ExtensionPrinciple.Proofs
