import ExtensionPrinciple.Proofs.CollarWeightedCauchySchwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Pairwise interval Cauchy–Schwarz estimate used for the stopped Volterra
forcing terms, latest TeX1120–1123. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The square of the sum of two interval integrals is controlled by the
combined square energies, when both interval lengths are at most `T`. -/
theorem interval_pair_integral_sq_le
    {a b c d T : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hLen₁ : b - a ≤ T) (hLen₂ : d - c ≤ T)
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc c d)) :
    ((∫ x in a..b, f x) + (∫ x in c..d, g x)) ^ 2 ≤
      2 * T * ((∫ x in a..b, (f x) ^ 2) + (∫ x in c..d, (g x) ^ 2)) := by
  have hCS₁ := collar_weighted_integral_mul_sq_le (a := a) (b := b)
    (w := fun _ : ℝ => (1 : ℝ)) (f := f) (g := fun _ : ℝ => (1 : ℝ))
    hab continuousOn_const hf continuousOn_const (by intro x hx; norm_num)
  have hCS₁' : (∫ x in a..b, f x) ^ 2 ≤
      (∫ x in a..b, (f x)^2) * (b - a) := by
    simpa using hCS₁
  have hEnergy₁ : 0 ≤ ∫ x in a..b, (f x)^2 :=
    intervalIntegral.integral_nonneg hab (by intro x hx; exact sq_nonneg _)
  have hBound₁ : (∫ x in a..b, f x) ^ 2 ≤
      T * (∫ x in a..b, (f x)^2) := by
    calc
      (∫ x in a..b, f x) ^ 2 ≤ (∫ x in a..b, (f x)^2) * (b-a) := hCS₁'
      _ ≤ (∫ x in a..b, (f x)^2) * T :=
        mul_le_mul_of_nonneg_left hLen₁ hEnergy₁
      _ = T * (∫ x in a..b, (f x)^2) := by ring
  have hCS₂ := collar_weighted_integral_mul_sq_le (a := c) (b := d)
    (w := fun _ : ℝ => (1 : ℝ)) (f := g) (g := fun _ : ℝ => (1 : ℝ))
    hcd continuousOn_const hg continuousOn_const (by intro x hx; norm_num)
  have hCS₂' : (∫ x in c..d, g x) ^ 2 ≤
      (∫ x in c..d, (g x)^2) * (d - c) := by
    simpa using hCS₂
  have hEnergy₂ : 0 ≤ ∫ x in c..d, (g x)^2 :=
    intervalIntegral.integral_nonneg hcd (by intro x hx; exact sq_nonneg _)
  have hBound₂ : (∫ x in c..d, g x) ^ 2 ≤
      T * (∫ x in c..d, (g x)^2) := by
    calc
      (∫ x in c..d, g x) ^ 2 ≤ (∫ x in c..d, (g x)^2) * (d-c) := hCS₂'
      _ ≤ (∫ x in c..d, (g x)^2) * T :=
        mul_le_mul_of_nonneg_left hLen₂ hEnergy₂
      _ = T * (∫ x in c..d, (g x)^2) := by ring
  calc
    ((∫ x in a..b, f x) + (∫ x in c..d, g x)) ^ 2
        ≤ 2 * ((∫ x in a..b, f x)^2 + (∫ x in c..d, g x)^2) := by
          nlinarith only [sq_nonneg ((∫ x in a..b, f x) - (∫ x in c..d, g x))]
    _ ≤ 2 * (T * (∫ x in a..b, (f x)^2) + T * (∫ x in c..d, (g x)^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hBound₁ hBound₂) (by norm_num)
    _ = 2 * T * ((∫ x in a..b, (f x)^2) + (∫ x in c..d, (g x)^2)) := by ring

end ExtensionPrinciple.Proofs
