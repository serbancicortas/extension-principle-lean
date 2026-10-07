import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! Internal observation-energy restriction for latest TeX1120–1123.
This generic calculus lemma is consumed with the literal source observation;
continuity supplies integrability, and no energy estimate is a root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Two overlapping component intervals consume at most the full observation. -/
theorem interval_observation_component_budget
    {S s t : ℝ} {R G : ℝ → ℝ}
    (hR : ContinuousOn R (Set.Icc 0 S))
    (hG : ContinuousOn G (Set.Icc 0 S))
    (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ S) :
    (∫ x in 0..s, (G x)^2) + (∫ x in t..s, (R x)^2) ≤
      ∫ x in 0..S, (R x)^2+(G x)^2 := by
  have hs0 : 0 ≤ s := ht.trans hts
  have hR0s := ((hR.pow 2).mono (Set.Icc_subset_Icc le_rfl hs)).intervalIntegrable_of_Icc (μ := volume) hs0
  have hG0s := ((hG.pow 2).mono (Set.Icc_subset_Icc le_rfl hs)).intervalIntegrable_of_Icc (μ := volume) hs0
  have hR0t := ((hR.pow 2).mono (Set.Icc_subset_Icc le_rfl (hts.trans hs))).intervalIntegrable_of_Icc (μ := volume) ht
  have hRts := ((hR.pow 2).mono (Set.Icc_subset_Icc ht hs)).intervalIntegrable_of_Icc (μ := volume) hts
  have hE0s := hR0s.add hG0s
  have hEsS := (((hR.pow 2).add (hG.pow 2)).mono
    (Set.Icc_subset_Icc hs0 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs
  have hNonnegR : 0 ≤ ∫ x in 0..t, (R x)^2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  have hNonnegE : 0 ≤ ∫ x in s..S, (R x)^2+(G x)^2 :=
    intervalIntegral.integral_nonneg hs (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hRadialAdd := intervalIntegral.integral_add_adjacent_intervals hR0t hRts
  have hEnergyAdd := intervalIntegral.integral_add_adjacent_intervals hE0s hEsS
  rw [intervalIntegral.integral_add hR0s hG0s] at hEnergyAdd
  simp only [Pi.pow_apply] at hRadialAdd hEnergyAdd
  linarith only [hRadialAdd,hEnergyAdd,hNonnegR,hNonnegE]

end ExtensionPrinciple.Proofs
