import Mathlib.Analysis.SpecificLimits.Basic
import ExtensionPrinciple.Internal.CylinderSelection

/-! Elementary properties of the literal dyadic radii used at the first
crossings. Source correspondence: bounded-blueshift-extension.tex,
lines 1859–1885. -/

namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- Positive dyadic radii decrease geometrically to zero. -/
theorem dyadicRadius_properties {b0 : ℝ} (hb0 : 0 < b0) :
    (∀ n : ℕ,
      0 < Internal.dyadicRadius b0 n ∧
      Internal.dyadicRadius b0 n ≤ b0 ∧
      Internal.dyadicRadius b0 (n + 1) = Internal.dyadicRadius b0 n / 2) ∧
    Antitone (Internal.dyadicRadius b0) ∧
    Tendsto (Internal.dyadicRadius b0) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hPow : 1 ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le n)
    refine ⟨div_pos hb0 (pow_pos (by norm_num) _), div_le_self hb0.le hPow, ?_⟩
    rw [Internal.dyadicRadius, Internal.dyadicRadius, pow_succ]
    field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
  · intro n m hnm
    have hPow : (2 : ℝ) ^ n ≤ 2 ^ m :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnm
    exact div_le_div_of_nonneg_left hb0.le (pow_pos (by norm_num) _) hPow
  · have hEq : (fun n : ℕ => Internal.dyadicRadius b0 n) =
        fun n => b0 * (1 / 2 : ℝ) ^ n := by
      funext n
      dsimp [Internal.dyadicRadius]
      field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
      have hPowNe : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      simpa [one_div, ← inv_pow, mul_comm] using
        (inv_mul_cancel₀ hPowNe).symm
    change Tendsto (fun n => Internal.dyadicRadius b0 n) atTop (𝓝 0)
    rw [hEq]
    simpa [mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul b0

end ExtensionPrinciple.Proofs
