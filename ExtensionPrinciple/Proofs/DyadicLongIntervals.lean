import Mathlib.Algebra.Order.Field.GeomSum
import ExtensionPrinciple.Internal.CylinderSelection

/-! A conditional dyadic interval-length lemma used in the cylinder selection.
Source correspondence: bounded-blueshift-extension.tex, lines 1867–1885.
The hypotheses are only the crossing sequence properties and its vanishing
normalized radius; all geometric inputs are supplied by their later producers. -/

namespace ExtensionPrinciple.Proofs
open Filter Topology Finset

private theorem dyadicRadius_add (b0 : ℝ) (n k : ℕ) :
    Internal.dyadicRadius b0 (n + k) =
      Internal.dyadicRadius b0 n * (1 / 2 : ℝ) ^ k := by
  simp only [Internal.dyadicRadius, pow_add, div_pow]
  field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0),
    pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
  ; ring

private theorem dyadicRadius_range_sum_bound {b0 : ℝ} (hb0 : 0 ≤ b0)
    (n k : ℕ) :
    (∑ j ∈ Finset.range k, Internal.dyadicRadius b0 (n + j)) ≤
      2 * Internal.dyadicRadius b0 n := by
  have hGeom := geom_sum_Ico_le_of_lt_one
    (x := (1 / 2 : ℝ)) (m := 0) (n := k)
    (by norm_num) (by norm_num)
  have hGeomBound :
      (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    calc
      (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) ≤
          (1 - (1 / 2 : ℝ))⁻¹ := by simpa using hGeom
      _ = 2 := by norm_num
  calc
    (∑ j ∈ Finset.range k, Internal.dyadicRadius b0 (n + j)) =
        ∑ j ∈ Finset.range k,
          Internal.dyadicRadius b0 n * (1 / 2 : ℝ) ^ j := by
            apply Finset.sum_congr rfl
            intro j _
            exact dyadicRadius_add b0 n j
    _ = Internal.dyadicRadius b0 n *
        ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
    _ ≤ Internal.dyadicRadius b0 n * 2 := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hb0 (by norm_num))
          exact hGeomBound
    _ = 2 * Internal.dyadicRadius b0 n := by ring

private theorem nat_telescope (u : ℕ → ℝ) (n k : ℕ) :
    u (n + k) - u n =
      ∑ j ∈ Finset.range k, (u (n + j + 1) - u (n + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ]
      calc
        u (n + k + 1) - u n =
            (u (n + k) - u n) + (u (n + k + 1) - u (n + k)) := by ring
        _ = _ := by rw [ih]

/-- If dyadic radii are negligible compared with the time remaining to zero,
then every tail contains an interval whose length dominates any prescribed
multiple of its left-endpoint radius. -/
theorem exists_dyadic_long_interval
    {b0 T : ℝ} (hb0 : 0 < b0) (hT : 0 < T)
    (u : ℕ → ℝ) (huNeg : ∀ n, u n < 0)
    (huTendsto : Tendsto u atTop (nhds 0))
    (hRadiusRatio : Tendsto
      (fun n => Internal.dyadicRadius b0 n / (-u n)) atTop (nhds 0)) :
    ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      T * Internal.dyadicRadius b0 n < u (n + 1) - u n := by
  intro n0
  by_contra hNoLong
  have hGapBound : ∀ n, n0 ≤ n →
      u (n + 1) - u n ≤ T * Internal.dyadicRadius b0 n := by
    intro n hn
    by_contra hNotBound
    exact hNoLong ⟨n, hn, lt_of_not_ge hNotBound⟩
  have hSmallRadius : ∀ᶠ n : ℕ in atTop,
      Internal.dyadicRadius b0 n / (-u n) < 1 / (2 * T) :=
    hRadiusRatio.eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * T)))
  obtain ⟨N, hN⟩ := (eventually_atTop.1 hSmallRadius)
  let n : ℕ := max n0 N
  have hn0 : n0 ≤ n := le_max_left _ _
  have hNn : N ≤ n := le_max_right _ _
  have hSmall := hN n hNn
  have hRadiusPos : 0 < Internal.dyadicRadius b0 n := by
    dsimp [Internal.dyadicRadius]
    positivity
  have huNeg' : 0 < -u n := neg_pos.mpr (huNeg n)
  have hScale : 2 * T * Internal.dyadicRadius b0 n < -u n := by
    have hDiv := (div_lt_iff₀ huNeg').mp hSmall
    have hTwoT : 0 < 2 * T := by positivity
    have hMul := mul_lt_mul_of_pos_left hDiv hTwoT
    have hMul' : (2 * T) * Internal.dyadicRadius b0 n < -u n := by
      convert hMul using 1
      field_simp [ne_of_gt hTwoT]
    nlinarith only [hMul']
  let gap : ℝ := -u n - 2 * T * Internal.dyadicRadius b0 n
  have hGapPos : 0 < gap := by dsimp [gap]; linarith
  have hNearZero : ∀ᶠ k : ℕ in atTop, -gap < u k :=
    huTendsto.eventually (Ioi_mem_nhds (by dsimp [gap]; linarith))
  obtain ⟨K, hK⟩ := (eventually_atTop.1 hNearZero)
  let N' : ℕ := max (n + 1) K
  have hnN' : n ≤ N' := le_trans (Nat.le_succ n) (le_max_left _ _)
  have hKN' : K ≤ N' := le_max_right _ _
  have huHigh : -gap < u N' := hK N' hKN'
  let k : ℕ := N' - n
  have hnAdd : n + k = N' := Nat.add_sub_of_le hnN'
  have hTel := nat_telescope u n k
  have hSumGap :
      (∑ j ∈ Finset.range k, (u (n + j + 1) - u (n + j))) ≤
        T * ∑ j ∈ Finset.range k, Internal.dyadicRadius b0 (n + j) := by
    calc
      (∑ j ∈ Finset.range k, (u (n + j + 1) - u (n + j))) ≤
          ∑ j ∈ Finset.range k,
            T * Internal.dyadicRadius b0 (n + j) := by
              apply Finset.sum_le_sum
              intro j _
              exact hGapBound (n + j) (le_trans hn0 (Nat.le_add_right n j))
      _ = T * ∑ j ∈ Finset.range k,
            Internal.dyadicRadius b0 (n + j) := by rw [Finset.mul_sum]
  have hSumRadius := dyadicRadius_range_sum_bound (le_of_lt hb0) n k
  have hTelBound : u N' - u n ≤ 2 * T * Internal.dyadicRadius b0 n := by
    rw [hnAdd] at hTel
    rw [hTel]
    calc
      (∑ j ∈ Finset.range k, (u (n + j + 1) - u (n + j))) ≤
          T * ∑ j ∈ Finset.range k, Internal.dyadicRadius b0 (n + j) := hSumGap
      _ ≤ T * (2 * Internal.dyadicRadius b0 n) :=
          mul_le_mul_of_nonneg_left hSumRadius hT.le
      _ = 2 * T * Internal.dyadicRadius b0 n := by ring
  have huContr : u N' ≤ u n + 2 * T * Internal.dyadicRadius b0 n := by
    linarith only [hTelBound]
  have huHigh' : u n + 2 * T * Internal.dyadicRadius b0 n < u N' := by
    dsimp [gap] at huHigh
    linarith only [huHigh]
  linarith only [huContr, huHigh']

end ExtensionPrinciple.Proofs
