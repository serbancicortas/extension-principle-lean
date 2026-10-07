import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Ordinary local calculus for the regularized square root in latest
TeX 1630–1644. The source producer later supplies nonnegativity and the
one-sided derivative inequality; neither is a new source-level premise. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Differentiate `sqrt (Q+ε)` without requiring `Q` to be positive, and
bound its derivative even when `dQ` is negative. -/
theorem regularized_sqrt_hasDerivWithinAt
    {L ε : ℝ} {Q dQ : ℝ → ℝ} {A : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hQ : 0 ≤ Q x)
    (hDerivative : HasDerivWithinAt Q (dQ x) S x)
    (hWork : dQ x ≤ Real.sqrt (2*L*Q x) * |A x|) :
    HasDerivWithinAt (fun y => Real.sqrt (Q y+ε))
      (dQ x/(2*Real.sqrt (Q x+ε))) S x ∧
      dQ x/(2*Real.sqrt (Q x+ε)) ≤ Real.sqrt (L/2)*|A x| := by
  have hQε : 0 < Q x+ε := add_pos_of_nonneg_of_pos hQ hε
  have hBase : HasDerivWithinAt (fun y => Q y+ε) (dQ x) S x :=
    hDerivative.add_const ε
  have hSqrtDerivative :
      HasDerivWithinAt (fun y => Real.sqrt (Q y+ε))
        (dQ x/(2*Real.sqrt (Q x+ε))) S x :=
    hBase.sqrt (ne_of_gt hQε)
  have hDen : 0 < 2*Real.sqrt (Q x+ε) := by positivity
  have hFactorNonneg : 0 ≤ Real.sqrt (L/2)*(2*Real.sqrt (Q x+ε)) := by
    positivity
  have hLE : 0 ≤ 2*L*ε := mul_nonneg (by positivity) hε.le
  have hRadicand : 2*L*Q x ≤
      (Real.sqrt (L/2)*(2*Real.sqrt (Q x+ε)))^2 := by
    calc
      2*L*Q x ≤ 2*L*(Q x+ε) := by nlinarith only [hLE]
      _ = (Real.sqrt (L/2)*(2*Real.sqrt (Q x+ε)))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg hL.le (by norm_num)),
          Real.sq_sqrt hQε.le]
        ring
  have hNumerator : Real.sqrt (2*L*Q x) ≤
      Real.sqrt (L/2)*(2*Real.sqrt (Q x+ε)) := by
    have h := Real.sqrt_le_sqrt hRadicand
    rw [Real.sqrt_sq_eq_abs,abs_of_nonneg hFactorNonneg] at h
    exact h
  have hFactor : Real.sqrt (2*L*Q x)/(2*Real.sqrt (Q x+ε)) ≤
      Real.sqrt (L/2) := (div_le_iff₀ hDen).2 hNumerator
  refine ⟨hSqrtDerivative,?_⟩
  calc
    dQ x/(2*Real.sqrt (Q x+ε)) ≤
        (Real.sqrt (2*L*Q x) * |A x|)/(2*Real.sqrt (Q x+ε)) :=
      div_le_div_of_nonneg_right hWork hDen.le
    _ = (Real.sqrt (2*L*Q x)/(2*Real.sqrt (Q x+ε)))*|A x| := by ring
    _ ≤ Real.sqrt (L/2)*|A x| :=
      mul_le_mul_of_nonneg_right hFactor (abs_nonneg _)

end ExtensionPrinciple.Proofs
