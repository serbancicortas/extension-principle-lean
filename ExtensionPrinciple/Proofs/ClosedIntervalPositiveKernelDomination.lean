import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! Elementary positive-kernel comparison for the original derivative
integrals, latest TeX1352–1373. Actual source consumers prove each comparison
premise; this generic calculus helper is not a source theorem premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem closedInterval_positiveKernel_abs_integral_bound
    {t s N : ℝ} {V f g : ℝ → ℝ} (hts : t ≤ s)
    (hV : ContinuousOn V (Set.Icc t s))
    (hf : ContinuousOn f (Set.Icc t s))
    (hg : ContinuousOn g (Set.Icc t s))
    (hVnonneg : ∀ x ∈ Set.Icc t s, 0 ≤ V x)
    (hBound : ∀ x ∈ Set.Icc t s, |f x| ≤ N*g x) :
    |∫ x in t..s, V x*f x| ≤ N*(∫ x in t..s, V x*g x) := by
  have hCompare := intervalIntegral.integral_mono_on (μ := volume) hts
    ((hV.mul hf).abs.intervalIntegrable_of_Icc hts)
    ((continuousOn_const.mul (hV.mul hg)).intervalIntegrable_of_Icc hts)
    (fun x hx => by
      change |V x*f x| ≤ N*(V x*g x)
      rw [abs_mul,abs_of_nonneg (hVnonneg x hx)]
      calc
        V x*|f x| ≤ V x*(N*g x) :=
          mul_le_mul_of_nonneg_left (hBound x hx) (hVnonneg x hx)
        _ = N*(V x*g x) := by ring)
  change (∫ x in t..s, |V x*f x|) ≤ (∫ x in t..s, N*(V x*g x)) at hCompare
  rw [intervalIntegral.integral_const_mul] at hCompare
  exact (intervalIntegral.abs_integral_le_integral_abs hts).trans hCompare

end ExtensionPrinciple.Proofs
