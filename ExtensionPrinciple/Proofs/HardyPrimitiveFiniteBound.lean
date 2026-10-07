import ExtensionPrinciple.Proofs.HardyPrimitiveIntegration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A finite Hardy estimate following from the integration-by-parts identity
for the primitive, latest TeX 1405–1420. This is an internal finite-interval
calculus estimate: continuity supplies all integrability, and no endpoint
vanishing or full Hardy inequality is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem finite_primitive_over_radius_square_bound
    {ε B : ℝ} {f : ℝ → ℝ} (hε : 0 < ε) (hεB : ε ≤ B)
    (hf : ContinuousOn f (Set.Icc 0 B)) :
    let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
    (∫ x in ε..B, (P x / x)^2) ≤
      2 * (P ε)^2/ε + 4 * (∫ x in 0..B, (f x)^2) := by
  let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
  let J : Set ℝ := Set.Icc ε B
  have hB : 0 < B := lt_of_lt_of_le hε hεB
  have hSub : J ⊆ Set.Icc 0 B :=
    Set.Icc_subset_Icc hε.le le_rfl
  have hPos : ∀ x ∈ J, 0 < x := by
    intro x hx
    exact lt_of_lt_of_le hε hx.1
  have hPDerivative : ∀ x ∈ J, HasDerivWithinAt P (f x) J x := by
    intro x hx
    have h := continuousOn_closed_interval_primitive_hasDerivWithinAt
      hB.le hf (hSub hx)
    change HasDerivWithinAt P (f x) (Set.Icc 0 B) x at h
    exact h.mono hSub
  have hPContinuous : ContinuousOn P J := by
    intro x hx
    exact (hPDerivative x hx).continuousWithinAt
  have hFContinuous : ContinuousOn f J := hf.mono hSub
  have hQuotientContinuous : ContinuousOn (fun x => P x / x) J :=
    hPContinuous.div continuousOn_id
      (fun x hx => ne_of_gt (hPos x hx))
  have hSquareContinuous : ContinuousOn (fun x => (P x / x)^2) J :=
    hQuotientContinuous.pow 2
  have hCrossContinuous : ContinuousOn (fun x => P x*f x/x) J :=
    (hPContinuous.mul hFContinuous).div continuousOn_id
      (fun x hx => ne_of_gt (hPos x hx))
  have hFullSquareContinuous : ContinuousOn (fun x => (f x)^2)
      (Set.Icc 0 B) := hf.pow 2
  have hSquareInt : IntervalIntegrable (fun x => (P x/x)^2)
      volume ε B :=
    hSquareContinuous.intervalIntegrable_of_Icc (μ := volume) hεB
  have hPartSquareInt : IntervalIntegrable (fun x => (f x)^2)
      volume ε B :=
    hFullSquareContinuous.mono hSub |>.intervalIntegrable_of_Icc
      (μ := volume) hεB
  have hBeforeSquareInt : IntervalIntegrable (fun x => (f x)^2)
      volume 0 ε :=
    hFullSquareContinuous.mono
      (Set.Icc_subset_Icc le_rfl hεB) |>.intervalIntegrable_of_Icc
      (μ := volume) hε.le
  have hSquareAdd := intervalIntegral.integral_add_adjacent_intervals
    hBeforeSquareInt hPartSquareInt
  have hBeforeNonneg : 0 ≤ ∫ x in 0..ε, (f x)^2 :=
    intervalIntegral.integral_nonneg hε.le
      (fun x _ => sq_nonneg (f x))
  have hPartBound : (∫ x in ε..B, (f x)^2) ≤
      ∫ x in 0..B, (f x)^2 := by
    linarith only [hSquareAdd, hBeforeNonneg]
  have hYoungPointwise : ∀ x ∈ J,
      2 * (P x*f x/x) ≤ (1/2:ℝ)*(P x/x)^2 + 2*(f x)^2 := by
    intro x hx
    have hCrossEq : P x*f x/x = (P x/x)*f x := by
      calc
        P x*f x/x = P x*f x*x⁻¹ := by rw [div_eq_mul_inv]
        _ = P x*x⁻¹*f x := by ring
        _ = (P x/x)*f x := by rw [div_eq_mul_inv]
    rw [hCrossEq]
    nlinarith only [sq_nonneg (P x/x - 2*f x)]
  have hYoungRightContinuous : ContinuousOn
      (fun x => (1/2:ℝ)*(P x/x)^2 + 2*(f x)^2) J := by
    exact ((continuousOn_const (c := (1/2:ℝ))).mul hSquareContinuous).add
      ((continuousOn_const (c := (2:ℝ))).mul (hFContinuous.pow 2))
  have hYoungLeftContinuous : ContinuousOn
      (fun x => 2*(P x*f x/x)) J :=
    continuousOn_const.mul hCrossContinuous
  have hYoungLeftInt : IntervalIntegrable
      (fun x => 2*(P x*f x/x)) volume ε B :=
    hYoungLeftContinuous.intervalIntegrable_of_Icc (μ := volume) hεB
  have hYoungRightInt : IntervalIntegrable
      (fun x => (1/2:ℝ)*(P x/x)^2 + 2*(f x)^2) volume ε B :=
    hYoungRightContinuous.intervalIntegrable_of_Icc (μ := volume) hεB
  have hYoungIntegral :
      (∫ x in ε..B, 2*(P x*f x/x)) ≤
        ∫ x in ε..B, ((1/2:ℝ)*(P x/x)^2 + 2*(f x)^2) :=
    intervalIntegral.integral_mono_on hεB hYoungLeftInt hYoungRightInt
      hYoungPointwise
  have hYoungIntegralRewritten :
      2 * (∫ x in ε..B, P x*f x/x) ≤
        (1/2) * (∫ x in ε..B, (P x/x)^2) +
          2 * (∫ x in ε..B, (f x)^2) := by
    rw [intervalIntegral.integral_add (hSquareInt.const_mul (1/2:ℝ))
      (hPartSquareInt.const_mul (2:ℝ)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hYoungIntegral
    exact hYoungIntegral
  have hIdentity := finite_primitive_over_radius_identity hε hεB hf
  change (∫ x in ε..B, (P x/x)^2) =
      (P ε)^2/ε - (P B)^2/B +
        2 * (∫ x in ε..B, P x*f x/x) at hIdentity
  have hEndpointNonneg : 0 ≤ (P B)^2/B :=
    div_nonneg (sq_nonneg (P B)) hB.le
  have hPartBoundTwice :
      2 * (∫ x in ε..B, (f x)^2) ≤
        2 * (∫ x in 0..B, (f x)^2) :=
    mul_le_mul_of_nonneg_left hPartBound (by norm_num : 0 ≤ (2:ℝ))
  have hIntermediate :
      (∫ x in ε..B, (P x/x)^2) ≤
        (P ε)^2/ε +
          (1/2) * (∫ x in ε..B, (P x/x)^2) +
            2 * (∫ x in 0..B, (f x)^2) := by
    calc
      (∫ x in ε..B, (P x/x)^2) =
          (P ε)^2/ε - (P B)^2/B +
            2 * (∫ x in ε..B, P x*f x/x) := hIdentity
      _ ≤ (P ε)^2/ε +
            2 * (∫ x in ε..B, P x*f x/x) := by
          linarith only [hEndpointNonneg]
      _ ≤ (P ε)^2/ε +
            (1/2) * (∫ x in ε..B, (P x/x)^2) +
              2 * (∫ x in ε..B, (f x)^2) := by
          linarith only [hYoungIntegralRewritten]
      _ ≤ (P ε)^2/ε +
            (1/2) * (∫ x in ε..B, (P x/x)^2) +
              2 * (∫ x in 0..B, (f x)^2) := by
          nlinarith only [hPartBoundTwice]
  change (∫ x in ε..B, (P x/x)^2) ≤
    2 * (P ε)^2/ε + 4 * (∫ x in 0..B, (f x)^2)
  rw [mul_div_assoc]
  linarith only [hIntermediate]

end ExtensionPrinciple.Proofs
