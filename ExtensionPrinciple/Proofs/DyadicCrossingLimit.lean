import ExtensionPrinciple.Proofs.DyadicCrossingBasics
import ExtensionPrinciple.Proofs.RadiusEnvelopeBounds
import ExtensionPrinciple.Proofs.DyadicRadiusCalculus
import Mathlib.Topology.Order.Basic

/-! The dyadic first-crossing times tend to the terminal face, latest
TeX1863–1870. Positivity of the radius envelope at each fixed negative time
forces every sufficiently small dyadic threshold to be crossed later. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_dyadicCrossing_tendsto_zero {ui ε late b0 : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) (hb0 : 0 < b0)
    (hInitial : b0 < Internal.radiusEnvelope ui F ε late) :
    Tendsto
      (fun n => Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n))
      atTop (𝓝 0) := by
  let un : ℕ → ℝ := fun n =>
    Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n)
  have hCross := source_dyadicCrossing_basic_properties
    hOriginal hε hLate hLate0 hBad hTerminal hb0 hInitial
  have hCrossPoint : ∀ n, un n ∈ Set.Ioo late 0 := by
    intro n
    exact (hCross.1 n).2.2.1
  have hEnvelopeAtCrossing : ∀ n,
      Internal.radiusEnvelope ui F ε (un n) ≤ Internal.dyadicRadius b0 n := by
    intro n
    exact (hCross.1 n).2.2.2.1
  have hDyadic := dyadicRadius_properties hb0
  have hEnvelopeAnti := source_radiusEnvelope_antitoneOn hOriginal hε hBad
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases haLate : a < late
    · filter_upwards [Filter.Eventually.of_forall hCrossPoint] with n hn
      exact haLate.trans hn.1
    · have hLateA : late ≤ a := le_of_not_gt haLate
      have haOriginal : a ∈ Set.Ico ui 0 := ⟨hLate.trans hLateA, ha⟩
      obtain ⟨_, _, hEnvelopePositive, _⟩ :=
        source_radiusEnvelope_positive_bounded hOriginal hε haOriginal hBad
      have hSmall : ∀ᶠ n : ℕ in atTop,
          Internal.dyadicRadius b0 n < Internal.radiusEnvelope ui F ε a :=
        (hDyadic.2.2.eventually (Iio_mem_nhds hEnvelopePositive))
      filter_upwards [hSmall] with n hSmall
      have hCrossAtN := hCross.1 n
      have hUnDomain : un n ∈ Set.Ico late 0 :=
        ⟨(hCrossAtN.2.2.1).1.le, (hCrossAtN.2.2.1).2⟩
      have hUnOriginal : un n ∈ Set.Ico ui 0 :=
        ⟨hLate.trans hUnDomain.1, hUnDomain.2⟩
      by_contra hNot
      have hUnLeA : un n ≤ a := le_of_not_gt hNot
      have hEnvelopeCompare :=
        hEnvelopeAnti hUnOriginal haOriginal hUnLeA
      exact (not_lt_of_ge (hEnvelopeCompare.trans (hEnvelopeAtCrossing n))) hSmall
  · intro b hb
    filter_upwards [Filter.Eventually.of_forall hCrossPoint] with n hn
    exact hn.2.trans hb

end ExtensionPrinciple.Proofs
