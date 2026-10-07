import ExtensionPrinciple.Proofs.ClosedIntervalPrimitiveDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Finite-interval integration-by-parts identity for the primitive used in
the Hardy argument, latest TeX lines 1405–1420. The primitive derivative is
obtained from the endpoint-safe closed-interval calculus provider; no endpoint
derivative or vanishing-boundary assertion is assumed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem finite_primitive_over_radius_identity
    {ε B : ℝ} {f : ℝ → ℝ} (hε : 0 < ε) (hεB : ε ≤ B)
    (hf : ContinuousOn f (Set.Icc 0 B)) :
    let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
    (∫ x in ε..B, (P x / x)^2) =
      (P ε)^2/ε - (P B)^2/B +
        2 * (∫ x in ε..B, P x*f x/x) := by
  let P : ℝ → ℝ := fun x => ∫ t in 0..x, f t
  let J : Set ℝ := Set.Icc ε B
  let Q : ℝ → ℝ := fun x => (P x)^2/x
  let G : ℝ → ℝ := fun x => 2*(P x*f x/x)-(P x/x)^2
  have hB : 0 ≤ B := (le_of_lt hε).trans hεB
  have hSub : J ⊆ Set.Icc 0 B := by
    exact Set.Icc_subset_Icc (le_of_lt hε) le_rfl
  have hPos : ∀ x ∈ J, 0 < x := by
    intro x hx
    exact lt_of_lt_of_le hε hx.1
  have hPrimitiveDerivative : ∀ x ∈ J,
      HasDerivWithinAt P (f x) J x := by
    intro x hx
    have h := continuousOn_closed_interval_primitive_hasDerivWithinAt
      hB hf (hSub hx)
    change HasDerivWithinAt P (f x) (Set.Icc 0 B) x at h
    exact h.mono hSub
  have hPrimitiveContinuous : ContinuousOn P J := by
    intro x hx
    exact (hPrimitiveDerivative x hx).continuousWithinAt
  have hFContinuous : ContinuousOn f J := hf.mono hSub
  have hQuotientContinuous : ContinuousOn (fun x => P x/x) J := by
    exact hPrimitiveContinuous.div continuousOn_id
      (fun x hx => ne_of_gt (hPos x hx))
  have hCrossContinuous : ContinuousOn (fun x => P x*f x/x) J := by
    exact (hPrimitiveContinuous.mul hFContinuous).div continuousOn_id
      (fun x hx => ne_of_gt (hPos x hx))
  have hQContinuous : ContinuousOn Q J := by
    exact (hPrimitiveContinuous.pow 2).div continuousOn_id
      (fun x hx => ne_of_gt (hPos x hx))
  have hGContinuous : ContinuousOn G J := by
    exact ((continuousOn_const (c := (2:ℝ))).mul hCrossContinuous).sub
      (hQuotientContinuous.pow 2)
  have hQDerivative : ∀ x ∈ J, HasDerivWithinAt Q (G x) J x := by
    intro x hx
    have hP := hPrimitiveDerivative x hx
    have hPpow : HasDerivWithinAt (fun y => (P y)^2)
        (2*P x*f x) J x := by
      have h := hP.pow 2
      convert h using 1 <;> norm_num [pow_one] <;> ring
    have hId : HasDerivWithinAt id 1 J x :=
      hasDerivWithinAt_id (x := x) (s := J)
    have hQuot := hPpow.div hId (ne_of_gt (hPos x hx))
    have hValue :
        ((2*P x*f x)*x-(P x)^2*1)/x^2 = G x := by
      dsimp [G]
      field_simp [ne_of_gt (hPos x hx)]
      <;> ring
    change HasDerivWithinAt Q (G x) J x
    exact hQuot.congr_deriv hValue
  have hAt : ∀ x ∈ Set.Ioo ε B, HasDerivAt Q (G x) x := by
    intro x hx
    exact (hQDerivative x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεB
    hQContinuous hAt (hGContinuous.intervalIntegrable_of_Icc (μ := volume) hεB)
  have hCrossInt : IntervalIntegrable (fun x => P x*f x/x) volume ε B :=
    hCrossContinuous.intervalIntegrable_of_Icc (μ := volume) hεB
  have hSquareInt : IntervalIntegrable (fun x => (P x/x)^2) volume ε B :=
    (hQuotientContinuous.pow 2).intervalIntegrable_of_Icc (μ := volume) hεB
  have hSplit :
      (∫ x in ε..B, G x) =
        2*(∫ x in ε..B, P x*f x/x) -
          (∫ x in ε..B, (P x/x)^2) := by
    calc
      (∫ x in ε..B, G x) =
          ∫ x in ε..B, 2*(P x*f x/x)-(P x/x)^2 := rfl
      _ = (∫ x in ε..B, 2*(P x*f x/x)) -
          (∫ x in ε..B, (P x/x)^2) := by
        rw [intervalIntegral.integral_sub (hCrossInt.const_mul (2:ℝ)) hSquareInt]
      _ = 2*(∫ x in ε..B, P x*f x/x) -
          (∫ x in ε..B, (P x/x)^2) := by
        rw [intervalIntegral.integral_const_mul]
  change (∫ x in ε..B, (P x/x)^2) =
    (P ε)^2/ε-(P B)^2/B+2*(∫ x in ε..B, P x*f x/x)
  dsimp [Q] at hFTC
  rw [hSplit] at hFTC
  linarith

end ExtensionPrinciple.Proofs
