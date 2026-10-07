import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Interval derivative-to-variation calculus for the source trace argument,
latest TeX1787–1793. Finiteness is proved in ENNReal before any toReal use.
Actual chart derivative premises are supplied by the source producers. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Set
open scoped NNReal ENNReal

theorem interval_derivative_total_variation_bound
    {a b M : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hDerivative : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hBound : ∀ x ∈ Icc a b, |f' x| ≤ M) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (M*(b-a)) ∧
    eVariationOn f (Icc a b) ≠ ⊤ ∧
    (eVariationOn f (Icc a b)).toReal ≤ M*(b-a) := by
  let N : ℝ≥0 := ⟨M,hM⟩
  have hLipschitz : LipschitzOnWith N f (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hDerivative (by
      intro x hx
      exact_mod_cast (show ‖f' x‖ ≤ M by simpa only [Real.norm_eq_abs] using hBound x hx))
  have hVariation := hLipschitz.comp_eVariationOn_le (g := id) (s := Icc a b)
    (fun x hx => hx)
  have hCast : (N : ℝ≥0∞) = ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hCast] at hVariation
  have hExtended : eVariationOn f (Icc a b) ≤ ENNReal.ofReal (M*(b-a)) := by
    simpa only [Function.comp_id,eVariationOn_id_Icc,ENNReal.ofReal_mul hM] using hVariation
  have hFinite : eVariationOn f (Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hExtended
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hExtended
  rw [ENNReal.toReal_ofReal (mul_nonneg hM (sub_nonneg.mpr hab))] at hReal
  exact ⟨hExtended,hFinite,hReal⟩

end ExtensionPrinciple.Proofs
