import ExtensionPrinciple.Proofs.SidewaysVolterraDecay
import ExtensionPrinciple.Proofs.SidewaysVolterraOrder

/-! Positive forcing comparison for the literal sideways Volterra operator,
latest TeX1123–1133. The source-facing consumer must prove its actual forcing
inequality; this helper adds no root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem sidewaysVolterra_forcing_lower_bound
    {T A M q : ℝ} {K f : Point → ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hK : ContinuousOn K (sidewaysTimeTriangle T))
    (hKBound : ∀ p ∈ sidewaysTimeTriangle T, |K p| ≤ A)
    (hKNonneg : ∀ p ∈ sidewaysTimeTriangle T, 0 ≤ K p)
    (hf : ContinuousOn f (sidewaysTimeTriangle T))
    (hfBound : ∀ p ∈ sidewaysTimeTriangle T, |f p| ≤ M)
    (hForcing : ∀ p ∈ sidewaysTimeTriangle T,
      q+sidewaysVolterraOperator K f p.1 p.2 ≤ f p) :
    ∀ p ∈ sidewaysTimeTriangle T, q ≤ f p := by
  have hContinuous := sidewaysVolterraIterate_continuousOn_triangle hT hK hf
  have hOpLe : ∀ p ∈ sidewaysTimeTriangle T,
      sidewaysVolterraOperator K f p.1 p.2 ≤ f p := by
    intro p hp
    exact (le_add_of_nonneg_left hq).trans (hForcing p hp)
  have hIterLe : ∀ n p, p ∈ sidewaysTimeTriangle T →
      sidewaysVolterraIterate K f n p ≤ f p := by
    intro n
    induction n with
    | zero => intro p hp; exact le_rfl
    | succ n ih =>
      intro p hp
      have hOrder := sidewaysVolterraOperator_mono_on_triangle
        hT hK hKNonneg (hContinuous n) hf ih p hp
      exact hOrder.trans (hOpLe p hp)
  intro p hp
  have hPositiveIter : ∀ n : ℕ, q+sidewaysVolterraIterate K f (n+1) p ≤ f p := by
    intro n
    have hOrder := sidewaysVolterraOperator_mono_on_triangle
      hT hK hKNonneg (hContinuous n) hf (hIterLe n) p hp
    exact (add_le_add le_rfl hOrder).trans (hForcing p hp)
  have hDecay := sidewaysVolterraIterate_tendsto_zero hT hA hM hK hKBound hf hfBound hp
  have hLimit : Tendsto (fun n : ℕ => q+sidewaysVolterraIterate K f (n+1) p)
      atTop (𝓝 q) := by
    simpa only [add_zero,Function.comp_apply] using tendsto_const_nhds.add
      (hDecay.comp (tendsto_add_atTop_nat 1))
  exact le_of_tendsto hLimit (Filter.Eventually.of_forall hPositiveIter)

end ExtensionPrinciple.Proofs
