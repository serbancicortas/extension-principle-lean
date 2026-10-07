import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! Internal flux-square estimate, latest TeX1095–1103. The margin
and trace functions are local data; the source consumer supplies them from
the actual boundary laws, never as an added root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem flux_square_bound {d q g : ℝ} (_hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d / 2 * (q^2 + (g-q)^2) ≤ 3/2*q^2 + g^2 := by
  have hSquares : 0 ≤ q^2+(g-q)^2 := add_nonneg (sq_nonneg q) (sq_nonneg (g-q))
  have hScale := mul_le_mul_of_nonneg_right hd1 hSquares
  nlinarith only [hScale,sq_nonneg (g+q)]

/-- Integrate the source pointwise flux comparison on its certified interval. -/
theorem interval_total_flux_square_bound {T : ℝ} {d q g : ℝ → ℝ}
    (hT : 0 ≤ T) (hd : ContinuousOn d (Set.Icc 0 T))
    (hq : ContinuousOn q (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hMargin : ∀ s ∈ Set.Icc 0 T, 0 ≤ d s ∧ d s ≤ 1) :
    (∫ s in 0..T, d s / 2 * ((q s)^2 + (g s-q s)^2)) ≤
      3/2*(∫ s in 0..T, (q s)^2) + (∫ s in 0..T, (g s)^2) := by
  have hLeft : IntervalIntegrable (fun s => d s/2*((q s)^2+(g s-q s)^2)) volume 0 T :=
    ((hd.div_const 2).mul ((hq.pow 2).add ((hg.sub hq).pow 2))).intervalIntegrable_of_Icc hT
  have hQ : IntervalIntegrable (fun s => (q s)^2) volume 0 T :=
    (hq.pow 2).intervalIntegrable_of_Icc hT
  have hG : IntervalIntegrable (fun s => (g s)^2) volume 0 T :=
    (hg.pow 2).intervalIntegrable_of_Icc hT
  have hCompare := intervalIntegral.integral_mono_on hT hLeft
    ((hQ.const_mul (3/2)).add hG)
    (fun s hs => flux_square_bound (hMargin s hs).1 (hMargin s hs).2)
  simpa only [intervalIntegral.integral_add (hQ.const_mul (3/2)) hG,
    intervalIntegral.integral_const_mul] using hCompare

end ExtensionPrinciple.Proofs
