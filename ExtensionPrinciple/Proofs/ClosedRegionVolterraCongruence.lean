import ExtensionPrinciple.Proofs.SidewaysVolterraOperator

/-! Certified-region congruence for the literal operator, latest TeX1261–1305.
This transports proved test-extension agreement through both integrals and
shows that off-region extension choices have no mathematical effect. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem closedRegion_sidewaysVolterraOperator_congr
    {S : Set Point} {K f g : Point → ℝ} {s t : ℝ}
    (hts : t ≤ s)
    (hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S)
    (hAgree : ∀ p ∈ S, f p = g p) :
    sidewaysVolterraOperator K f s t = sidewaysVolterraOperator K g s t := by
  unfold sidewaysVolterraOperator
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [Set.uIcc_of_le hts] at hσ
  apply intervalIntegral.integral_congr
  intro z hz
  rw [Set.uIcc_of_le hσ.1] at hz
  change K (σ,z)*f (σ,z) = K (σ,z)*g (σ,z)
  rw [hAgree (σ,z) (hPoints σ hσ z hz)]

end ExtensionPrinciple.Proofs
