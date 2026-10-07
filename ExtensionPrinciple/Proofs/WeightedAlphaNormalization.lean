import ExtensionPrinciple.Proofs.RadialCalculus

/-! Quotient normalization of the explicit weighted-alpha transport input,
sourceTeX711–759. The imported BV52 law remains an explicit theorem premise. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Divide the imported weighted-alpha transport law by the source radius.
The radius derivative and all nonzero denominators follow from SourceSolution. -/
theorem source_weightedAlphaDerivative_div_radius_hasDerivWithinAt
    {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F)
    (hBV52 : WeightedAlphaDerivativeULaw D F)
    {p : Point} (hp : p ∈ D.offAxis) :
    HasDerivWithinAt
      (fun u => weightedAlphaDerivative D F u p.2 / F.r u p.2)
      (2 * blueshiftDensity F p.1 p.2 *
          (weightedAlphaDerivative D F p.1 p.2 / F.r p.1 p.2) +
        (-F.nu p.1 p.2) /
          ((1 - mu F p.1 p.2) * F.r p.1 p.2 ^ 2) *
          scalarRatio F p.1 p.2 *
            ((scalarRatio F p.1 p.2) ^ 2 - 3 * mu F p.1 p.2))
      (D.uSlice p.2) p.1 := by
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨hRadiusU, _, _, _, _, _, _, _, _, _⟩
  have hpPoints : p ∈ D.points := hp.1
  have hRadius := hCentre.2.2.2.2 p hp
  have hOneMinus : 0 < 1 - mu F p.1 p.2 :=
    sub_pos.mpr (hSigns p hpPoints).2.2.2
  have hWeighted := hBV52 p hp
  have hRadiusDerivative := hRadiusU p hpPoints
  have hQuotient := hWeighted.div hRadiusDerivative (ne_of_gt hRadius)
  apply hQuotient.congr_deriv
  dsimp [blueshiftDensity]
  field_simp [ne_of_gt hRadius, ne_of_gt hOneMinus] <;> ring

end ExtensionPrinciple.Proofs
