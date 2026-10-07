import ExtensionPrinciple.Proofs.CharacteristicCalculus
import Mathlib.Algebra.QuadraticDiscriminant

/-! Weighted Cauchy–Schwarz needed internally in latest TeX 1006–1012.
Continuous functions on the actual finite segment supply all integrability;
nonnegative weight is a local analytic condition discharged by source signs. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Weighted Cauchy–Schwarz on an ordered closed finite interval. -/
theorem collar_weighted_integral_mul_sq_le {a b : ℝ} {w f g : ℝ → ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Set.Icc a b))
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hwNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) :
    (∫ x in a..b, w x * f x * g x)^2 ≤
      (∫ x in a..b, w x * (f x)^2) *
        (∫ x in a..b, w x * (g x)^2) := by
  have hF : IntervalIntegrable (fun x => w x*(f x)^2) volume a b := (hw.mul (hf.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have hG : IntervalIntegrable (fun x => w x*(g x)^2) volume a b := (hw.mul (hg.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have hFG : IntervalIntegrable (fun x => w x*f x*g x) volume a b := ((hw.mul hf).mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hQuadratic : ∀ t : ℝ,
      0 ≤ (∫ x in a..b, w x * (g x)^2) * (t*t) +
        (-2*(∫ x in a..b, w x*f x*g x))*t +
        (∫ x in a..b, w x*(f x)^2) := by
    intro t
    have hNonneg : 0 ≤ ∫ x in a..b, w x * (f x-t*g x)^2 :=
      intervalIntegral.integral_nonneg hab
        (fun x hx => mul_nonneg (hwNonneg x hx) (sq_nonneg _))
    have hExpansion : (fun x => w x*(f x-t*g x)^2) =
        (fun x => (t*t)*(w x*(g x)^2) +
          (-2*t)*(w x*f x*g x) + w x*(f x)^2) := by
      funext x
      ring
    rw [hExpansion, intervalIntegral.integral_add
      ((hG.const_mul (t*t)).add (hFG.const_mul (-2*t))) hF,
      intervalIntegral.integral_add (hG.const_mul (t*t)) (hFG.const_mul (-2*t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hNonneg
    nlinarith only [hNonneg]
  have hDiscriminant := discrim_le_zero hQuadratic
  dsimp [discrim] at hDiscriminant
  nlinarith only [hDiscriminant]

end ExtensionPrinciple.Proofs
