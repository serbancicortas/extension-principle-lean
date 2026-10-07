import ExtensionPrinciple.Internal.CylinderSelection
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-! Selection of the source's late triangle with terminal mu at most epsilon,
latest TeX1827–1834. Terminal decay is the already proved P18 output, not a
new premise of either frozen root proposition. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem terminal_decay_late_cone_smallness {ui ε : ℝ} {F : NullFields}
    (hui : ui < 0) (hε : 0 < ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) :
    ∃ late : ℝ, ui < late ∧ late < 0 ∧
      ∀ u ∈ Set.Ico late 0, mu F u 0 ≤ ε := by
  have hSmall : ∀ᶠ u in Internal.endpointFilter ui, mu F u 0 < ε :=
    hTerminal.2.2.1.eventually (eventually_lt_nhds hε)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hSmall
  let late := max (ui/2) (-δ/2)
  have huiHalf : ui < ui/2 := by linarith
  have hLateLower : ui < late := huiHalf.trans_le (le_max_left _ _)
  have hLateUpper : late < 0 := by
    dsimp [late]
    exact max_lt (by linarith) (by linarith)
  refine ⟨late,hLateLower,hLateUpper,?_⟩
  intro u hu
  have hULower : -δ/2 ≤ u := (le_max_right _ _).trans hu.1
  have hDistance : dist u 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_neg hu.2]
    linarith
  exact (hBall ⟨Metric.mem_ball.mpr hDistance,
    ⟨hLateLower.trans_le hu.1,hu.2⟩⟩).le

end ExtensionPrinciple.Proofs
