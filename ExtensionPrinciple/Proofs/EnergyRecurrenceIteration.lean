import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Ordinary recurrence iteration and geometric-tail selection, latest TeX
1795–1819. These helpers use only real-number recurrence data; source-facing
consumers must derive their hypotheses from the actual boundary intervals. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- A nonnegative affine error in a contractive scalar recurrence contributes
at most its geometric-series sum. -/
theorem affine_recurrence_geometric_bound
    {E : ℕ → ℝ} {q A : ℝ} (n : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hA : 0 ≤ A)
    (hStep : ∀ k, k < n → E (k + 1) ≤ q * E k + A) :
    E n ≤ q ^ n * E 0 + A / (1 - q) := by
  have hDen : 0 < 1 - q := by linarith
  have hTailNonneg : 0 ≤ A / (1 - q) := div_nonneg hA hDen.le
  revert hStep
  induction n with
  | zero =>
      intro hStep
      simpa only [pow_zero, one_mul] using
        (le_add_of_nonneg_right hTailNonneg : E 0 ≤ E 0 + A / (1 - q))
  | succ n ih =>
      intro hStep
      have hPrevStep : ∀ k, k < n → E (k + 1) ≤ q * E k + A := by
        intro k hk
        exact hStep k (Nat.lt_trans hk (Nat.lt_succ_self n))
      have hPrev := ih hPrevStep
      calc
        E (n + 1) ≤ q * E n + A := hStep n (Nat.lt_succ_self n)
        _ ≤ q * (q ^ n * E 0 + A / (1 - q)) + A :=
          by
            have hMul := mul_le_mul_of_nonneg_left hPrev hq0
            linarith only [hMul]
        _ = q ^ (n + 1) * E 0 + A / (1 - q) := by
          rw [pow_succ]
          field_simp [ne_of_gt hDen]
          <;> ring

/-- Once epsilon is fixed, a geometric transient is eventually below it.
This preserves the paper's epsilon-first, index-second quantifier order. -/
theorem exists_nat_geometric_cutoff
    {q B ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, q ^ n * B < ε := by
  have hPow : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hScaled : Tendsto (fun n : ℕ => q ^ n * B) atTop (𝓝 0) := by
    simpa only [mul_comm, mul_zero] using hPow.const_mul B
  have hEventually : ∀ᶠ n : ℕ in atTop, q ^ n * B < ε :=
    hScaled.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  exact ⟨N, fun n hn => hN n hn⟩

end ExtensionPrinciple.Proofs
