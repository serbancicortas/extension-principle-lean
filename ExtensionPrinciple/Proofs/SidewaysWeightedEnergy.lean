import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A generic weighted positive-part energy estimate, corresponding to the
last comparison in latest TeX 1137–1140. Source-specific bounds are discharged
by later stopped-chart consumers. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A pointwise comparison with a positive weight controls the weighted
positive-part square by the unweighted square of the comparison function. -/
theorem sidewaysWeightedPositivePartEnergy_bound
    {a b K : ℝ} {f g w : ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc a b))
    (hwPos : ∀ x ∈ Set.Icc a b, 0 < w x)
    (hwInv : ∀ x ∈ Set.Icc a b, (w x)⁻¹ ≤ K)
    (hPointwise : ∀ x ∈ Set.Icc a b,
      max (f x) 0 ≤ |g x| / w x) :
    (∫ x in a..b, (max (f x) 0) ^ 2 * w x) ≤
      K * (∫ x in a..b, (g x) ^ 2) := by
  let P : ℝ → ℝ := fun x => (max (f x) 0) ^ 2 * w x
  let Q : ℝ → ℝ := fun x => (g x) ^ 2
  have hPositivePartContinuous :
      ContinuousOn (fun x => max (f x) 0) (Set.Icc a b) := by
    change ContinuousOn
      ((fun p : ℝ × ℝ => max p.1 p.2) ∘ fun x => (f x, 0)) (Set.Icc a b)
    exact continuous_max.continuousOn.comp
      (hf.prodMk continuousOn_const) (by intro x hx; exact Set.mem_univ _)
  have hPContinuous : ContinuousOn P (Set.Icc a b) := by
    dsimp [P]
    exact hPositivePartContinuous.pow 2 |>.mul hw
  have hQContinuous : ContinuousOn Q (Set.Icc a b) := by
    dsimp [Q]
    exact hg.pow 2
  have hKQContinuous : ContinuousOn (fun x => K * Q x) (Set.Icc a b) :=
    continuousOn_const.mul hQContinuous
  have hPointwiseBound : ∀ x ∈ Set.Icc a b, P x ≤ K * Q x := by
    intro x hx
    have hwx := hwPos x hx
    have hInvx := hwInv x hx
    have hMaxNonneg : 0 ≤ max (f x) 0 := le_max_right _ _
    have hRatioNonneg : 0 ≤ |g x| / w x :=
      div_nonneg (abs_nonneg _) hwx.le
    have hSquareBound : (max (f x) 0) ^ 2 ≤ (|g x| / w x) ^ 2 :=
      (sq_le_sq₀ hMaxNonneg hRatioNonneg).mpr (hPointwise x hx)
    have hWeightedSquare :
        (max (f x) 0) ^ 2 * w x ≤ (|g x| / w x) ^ 2 * w x :=
      mul_le_mul_of_nonneg_right hSquareBound hwx.le
    have hRatioIdentity : (|g x| / w x) ^ 2 * w x = (g x) ^ 2 * (w x)⁻¹ := by
      rw [div_pow, sq_abs]
      field_simp [ne_of_gt hwx]
    have hReciprocalBound :
        (g x) ^ 2 * (w x)⁻¹ ≤ K * (g x) ^ 2 := by
      calc
        (g x) ^ 2 * (w x)⁻¹ ≤ (g x) ^ 2 * K :=
          mul_le_mul_of_nonneg_left hInvx (sq_nonneg _)
        _ = K * (g x) ^ 2 := by ring
    calc
      P x = (max (f x) 0) ^ 2 * w x := rfl
      _ ≤ (|g x| / w x) ^ 2 * w x := hWeightedSquare
      _ = (g x) ^ 2 * (w x)⁻¹ := hRatioIdentity
      _ ≤ K * (g x) ^ 2 := hReciprocalBound
      _ = K * Q x := rfl
  have hPIntegrable : IntervalIntegrable P volume a b :=
    hPContinuous.intervalIntegrable_of_Icc hab
  have hKQIntegrable : IntervalIntegrable (fun x => K * Q x) volume a b :=
    hKQContinuous.intervalIntegrable_of_Icc hab
  have hIntegralBound := intervalIntegral.integral_mono_on hab
    hPIntegrable hKQIntegrable hPointwiseBound
  simpa only [P, Q, intervalIntegral.integral_const_mul] using hIntegralBound

end ExtensionPrinciple.Proofs
