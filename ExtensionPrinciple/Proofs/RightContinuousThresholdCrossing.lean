import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-! Attainment of the first threshold for a right-continuous source envelope,
latest TeX1859–1874. The threshold set is literal and certified nonempty;
the actual envelope and this certification are supplied by proved producers. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem right_continuous_threshold_infimum {late b : ℝ} {f : ℝ → ℝ}
    (hNonempty : {u : ℝ | u ∈ Set.Ico late 0 ∧ f u ≤ b}.Nonempty)
    (hRight : ∀ u ∈ Set.Ico late 0,
      ContinuousWithinAt f (Set.Ici u ∩ Set.Ico late 0) u)
    (hInitial : b < f late) :
    let x := sInf {u : ℝ | u ∈ Set.Ico late 0 ∧ f u ≤ b}
    late < x ∧ x < 0 ∧ f x ≤ b ∧
      ∀ u ∈ Set.Ico late 0, u < x → b < f u := by
  let s : Set ℝ := {u | u ∈ Set.Ico late 0 ∧ f u ≤ b}
  let x := sInf s
  have hBdd : BddBelow s := ⟨late,fun u hu => hu.1.1⟩
  have hLower : late ≤ x := le_csInf hNonempty (fun u hu => hu.1.1)
  obtain ⟨z,hz⟩ := hNonempty
  have hUpper : x < 0 := (csInf_le hBdd hz).trans_lt hz.1.2
  have hMem : x ∈ Set.Ico late 0 := ⟨hLower,hUpper⟩
  have hValue : f x ≤ b := by
    by_contra hNot
    have hAbove : b < f x := lt_of_not_ge hNot
    have hGood : {u : ℝ | b < f u} ∈ 𝓝[Set.Ici x ∩ Set.Ico late 0] x :=
      (hRight x hMem).eventually (eventually_gt_nhds hAbove)
    obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hGood
    obtain ⟨w,hw,hwUpper⟩ := exists_lt_of_csInf_lt (show s.Nonempty from ⟨z,hz⟩) (show x < x+δ by linarith)
    have hxw : x ≤ w := csInf_le hBdd hw
    have hDist : dist w x < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxw)]
      linarith
    have hBad := hBall ⟨Metric.mem_ball.mpr hDist,⟨hxw,hw.1⟩⟩
    exact (not_lt_of_ge hw.2) hBad
  have hStrict : late < x := by
    by_contra hNotStrict
    have hSame : x = late := le_antisymm (le_of_not_gt hNotStrict) hLower
    rw [hSame] at hValue
    exact (not_lt_of_ge hValue) hInitial
  refine ⟨hStrict,hUpper,hValue,?_⟩
  intro u hu hux
  by_contra hNot
  have hMember : u ∈ s := ⟨hu,le_of_not_gt hNot⟩
  exact (not_lt_of_ge (csInf_le hBdd hMember)) hux

end ExtensionPrinciple.Proofs
