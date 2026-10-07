import ExtensionPrinciple.Proofs.IntervalVariationCellError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A finite partition aggregates the local derivative-variation estimate from
latest TeX 1628–1651. The coordinates are actual finite data; no variation
finiteness assumption is used. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set
open MeasureTheory

/-- Sum the local cell estimate over a monotone finite partition. -/
theorem interval_variation_partition_error
    {a b ε : ℝ} {n : ℕ} {t z : ℕ → ℝ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hε : 0 ≤ ε)
    (ht0 : t 0 = a) (htn : t n = b)
    (htMono : ∀ i, i < n → t i ≤ t (i + 1))
    (htRange : ∀ i, i ≤ n → t i ∈ Icc a b)
    (hf' : ContinuousOn f' (Icc a b))
    (hDerivative : ∀ x ∈ Icc a b,
      HasDerivWithinAt f (f' x) (Icc a b) x)
    (hOscillation : ∀ i, i < n → ∀ x ∈ Icc (t i) (t (i + 1)),
      |f' x-z i| ≤ ε) :
    (∫ x in a..b, |f' x|) ≤
      (∑ i ∈ Finset.range n, |f (t (i + 1))-f (t i)|) + 2*ε*(b-a) := by
  have hCellSubset : ∀ i, i < n → Icc (t i) (t (i + 1)) ⊆ Icc a b := by
    intro i hi x hx
    have hiRange := htRange i (Nat.le_of_lt hi)
    have hiSuccRange := htRange (i + 1) (Nat.succ_le_of_lt hi)
    exact ⟨hiRange.1.trans hx.1, hx.2.trans hiSuccRange.2⟩

  have hCellIntegrable : ∀ i, i < n →
      IntervalIntegrable (fun x => |f' x|) volume (t i) (t (i + 1)) := by
    intro i hi
    exact (hf'.abs.mono (hCellSubset i hi)).intervalIntegrable_of_Icc
      (htMono i hi)

  have hCellIntegralSum := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (f := fun x => |f' x|) (a := t) (n := n)
      (fun i hi => hCellIntegrable i hi)
  have hFullIntegralSum :
      (∑ i ∈ Finset.range n, ∫ x in t i..t (i + 1), |f' x|) =
        ∫ x in a..b, |f' x| := by
    simpa only [ht0, htn] using hCellIntegralSum

  have hCellEstimate : ∀ i, i < n →
      (∫ x in t i..t (i + 1), |f' x|) ≤
        |f (t (i + 1))-f (t i)| + 2*ε*(t (i + 1)-t i) := by
    intro i hi
    have h := interval_variation_cell_error (htMono i hi) hε
      (hf'.mono (hCellSubset i hi))
      (fun x hx => (hDerivative x (hCellSubset i hi hx)).mono (hCellSubset i hi))
      (hOscillation i hi)
    linarith only [h]

  have hCellSumBound :
      (∑ i ∈ Finset.range n, ∫ x in t i..t (i + 1), |f' x|) ≤
        ∑ i ∈ Finset.range n,
          (|f (t (i + 1))-f (t i)| + 2*ε*(t (i + 1)-t i)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact hCellEstimate i (Finset.mem_range.mp hi)

  have hLengthSum :
      (∑ i ∈ Finset.range n, (t (i + 1)-t i)) = b-a := by
    rw [Finset.sum_range_sub, htn, ht0]

  have hErrorSum :
      (∑ i ∈ Finset.range n, 2*ε*(t (i + 1)-t i)) = 2*ε*(b-a) := by
    rw [← Finset.mul_sum, hLengthSum]

  have hCellSumRewrite :
      (∑ i ∈ Finset.range n,
        (|f (t (i + 1))-f (t i)| + 2*ε*(t (i + 1)-t i))) =
      (∑ i ∈ Finset.range n, |f (t (i + 1))-f (t i)|) + 2*ε*(b-a) := by
    rw [Finset.sum_add_distrib, hErrorSum]

  calc
    (∫ x in a..b, |f' x|) =
        ∑ i ∈ Finset.range n, ∫ x in t i..t (i + 1), |f' x| :=
      hFullIntegralSum.symm
    _ ≤ ∑ i ∈ Finset.range n,
        (|f (t (i + 1))-f (t i)| + 2*ε*(t (i + 1)-t i)) := hCellSumBound
    _ = (∑ i ∈ Finset.range n, |f (t (i + 1))-f (t i)|) + 2*ε*(b-a) :=
      hCellSumRewrite

end ExtensionPrinciple.Proofs
