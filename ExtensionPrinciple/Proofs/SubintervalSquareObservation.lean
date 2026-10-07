import ExtensionPrinciple.Proofs.CollarWeightedCauchySchwarz

/-! Compact-interval Cauchy–Schwarz with the actual full square observation,
latest TeX1227–1239. This calculus helper will be applied to the produced
late-axis label and actual normalized boundary radial derivative. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem subinterval_integral_sq_le_full_square
    {S a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S)
    (hf : ContinuousOn f (Set.Icc 0 S)) :
    (∫ t in a..b, f t)^2 ≤ (b-a)*(∫ t in 0..S,(f t)^2) := by
  have hSub : Set.Icc a b ⊆ Set.Icc 0 S := Set.Icc_subset_Icc ha hb
  have hSquares := hf.pow 2
  have hPart : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    (hSquares.mono hSub).intervalIntegrable_of_Icc hab
  have hBefore : IntervalIntegrable (fun t => (f t)^2) volume 0 a :=
    (hSquares.mono (Set.Icc_subset_Icc le_rfl (hab.trans hb))).intervalIntegrable_of_Icc ha
  have hAfter : IntervalIntegrable (fun t => (f t)^2) volume b S :=
    (hSquares.mono (Set.Icc_subset_Icc (ha.trans hab) le_rfl)).intervalIntegrable_of_Icc hb
  have hThrough := hBefore.trans hPart
  have hAddFirst := intervalIntegral.integral_add_adjacent_intervals hBefore hPart
  have hAddLast := intervalIntegral.integral_add_adjacent_intervals hThrough hAfter
  have hNonnegBefore : 0 ≤ ∫ t in 0..a,(f t)^2 :=
    intervalIntegral.integral_nonneg ha (fun t _ => sq_nonneg _)
  have hNonnegAfter : 0 ≤ ∫ t in b..S,(f t)^2 :=
    intervalIntegral.integral_nonneg hb (fun t _ => sq_nonneg _)
  have hPartLe : (∫ t in a..b,(f t)^2) ≤ ∫ t in 0..S,(f t)^2 := by
    linarith only [hAddFirst,hAddLast,hNonnegBefore,hNonnegAfter]
  have hCS := collar_weighted_integral_mul_sq_le (a := a) (b := b)
    (w := fun _ : ℝ => (1 : ℝ)) (f := f) (g := fun _ : ℝ => (1 : ℝ))
    hab continuousOn_const (hf.mono hSub) continuousOn_const (fun t _ => by norm_num)
  have hBound : (∫ t in a..b,f t)^2 ≤ (∫ t in a..b,(f t)^2)*(b-a) := by
    simpa using hCS
  exact hBound.trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hPartLe (sub_nonneg.mpr hab))

end ExtensionPrinciple.Proofs
