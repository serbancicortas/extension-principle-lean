import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! The source mixed work and negative square consume at most the full
square observation, latest TeX1190–1197. This calculus helper is applied to
the actual normalized boundary traces, whose continuity is proved internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem interval_energy_integral_abs_le_square_observation
    {S s : ℝ} {A Q : ℝ → ℝ}
    (hA : ContinuousOn A (Set.Icc 0 S))
    (hQ : ContinuousOn Q (Set.Icc 0 S)) (hs : s ∈ Set.Icc 0 S) :
    |∫ t in 0..s, A t*Q t-(Q t)^2/2| ≤
      ∫ t in 0..S, (A t)^2+(Q t)^2 := by
  have hSub : Set.Icc 0 s ⊆ Set.Icc 0 S := Set.Icc_subset_Icc le_rfl hs.2
  have hWork : ContinuousOn (fun t => A t*Q t-(Q t)^2/2) (Set.Icc 0 S) :=
    (hA.mul hQ).sub ((hQ.pow 2).div_const 2)
  have hObs : ContinuousOn (fun t => (A t)^2+(Q t)^2) (Set.Icc 0 S) :=
    (hA.pow 2).add (hQ.pow 2)
  have hPartial : IntervalIntegrable (fun t => (A t)^2+(Q t)^2) volume 0 s :=
    (hObs.mono hSub).intervalIntegrable_of_Icc hs.1
  have hRest : IntervalIntegrable (fun t => (A t)^2+(Q t)^2) volume s S :=
    (hObs.mono (Set.Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
  have hAbsPartial : IntervalIntegrable (fun t => |A t*Q t-(Q t)^2/2|) volume 0 s :=
    (hWork.abs.mono hSub).intervalIntegrable_of_Icc hs.1
  have hCompare := intervalIntegral.integral_mono_on hs.1 hAbsPartial hPartial
    (fun t _ => (abs_le).2 ⟨by nlinarith only [sq_nonneg (A t+Q t),sq_nonneg (A t),sq_nonneg (Q t)],
      by nlinarith only [sq_nonneg (A t-Q t),sq_nonneg (A t),sq_nonneg (Q t)]⟩)
  have hNonneg : 0 ≤ ∫ t in s..S, (A t)^2+(Q t)^2 :=
    intervalIntegral.integral_nonneg hs.2
      (fun t _ => add_nonneg (sq_nonneg (A t)) (sq_nonneg (Q t)))
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hPartial hRest
  exact (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
    (hCompare.trans (by linarith only [hAdd,hNonneg]))

end ExtensionPrinciple.Proofs
