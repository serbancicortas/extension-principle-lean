import ExtensionPrinciple.Proofs.SidewaysVolterraIterates
import Mathlib.Analysis.SpecificLimits.Normed

/-! Vanishing of the actual literal Volterra iterates from the ordered-time
factorial estimate, latest TeX1127–1132. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem sidewaysVolterraIterate_tendsto_zero
    {T A M : ℝ} {K f : Point → ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hK : ContinuousOn K (sidewaysTimeTriangle T))
    (hKBound : ∀ p ∈ sidewaysTimeTriangle T, |K p| ≤ A)
    (hf : ContinuousOn f (sidewaysTimeTriangle T))
    (hfBound : ∀ p ∈ sidewaysTimeTriangle T, |f p| ≤ M)
    {p : Point} (hp : p ∈ sidewaysTimeTriangle T) :
    Tendsto (fun n => sidewaysVolterraIterate K f n p) atTop (𝓝 0) := by
  have hBound := sidewaysVolterraIterate_factorial_bound hT hA hM hK hKBound hf hfBound
  have hMajor : Tendsto (fun n : ℕ => M * ((A*T*p.1)^n / (Nat.factorial n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (A*T*p.1)).tendsto_atTop_zero.const_mul M
  have hNorm : Tendsto (fun n => ‖sidewaysVolterraIterate K f n p‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hMajor
    rw [Real.norm_eq_abs]
    calc
      |sidewaysVolterraIterate K f n p| ≤
          M*(A*T)^n*p.1^n/(Nat.factorial n : ℝ) := hBound n p hp
      _ = M*((A*T*p.1)^n/(Nat.factorial n : ℝ)) := by
        simp only [mul_pow]
        ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm

end ExtensionPrinciple.Proofs
