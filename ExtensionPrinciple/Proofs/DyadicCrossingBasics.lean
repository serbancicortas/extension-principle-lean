import ExtensionPrinciple.Proofs.EnvelopeCrossingOrder
import ExtensionPrinciple.Proofs.DyadicRadiusCalculus

/-! Certified dyadic first crossings and their ordering, latest TeX1859–1874.
The times are the literal frozen infima; no distinct-time assumption is added. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_dyadicCrossing_basic_properties {ui ε late b0 : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) (hb0 : 0 < b0)
    (hInitial : b0 < Internal.radiusEnvelope ui F ε late) :
    let un := fun n => Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n)
    (∀ n : ℕ, (Internal.crossingSet ui F ε late (Internal.dyadicRadius b0 n)).Nonempty ∧
      BddBelow (Internal.crossingSet ui F ε late (Internal.dyadicRadius b0 n)) ∧
      un n ∈ Set.Ioo late 0 ∧
      Internal.radiusEnvelope ui F ε (un n) ≤ Internal.dyadicRadius b0 n ∧
      (∀ u ∈ Set.Ico late 0, u < un n →
        Internal.dyadicRadius b0 n < Internal.radiusEnvelope ui F ε u) ∧
      (∀ u ∈ Set.Ico (un n) (un (n+1)),
        Internal.dyadicRadius b0 n/2 < Internal.radiusEnvelope ui F ε u)) ∧
    Monotone un := by
  dsimp only
  have hRadii := dyadicRadius_properties hb0
  have hInitialN : ∀ n : ℕ, Internal.dyadicRadius b0 n < Internal.radiusEnvelope ui F ε late :=
    fun n => (hRadii.1 n).2.1.trans_lt hInitial
  let props := fun n => source_firstCrossing_properties hOriginal hε hLate hLate0 hBad hTerminal
    (hRadii.1 n).1 (hInitialN n)
  refine ⟨?_,?_⟩
  · intro n
    have hPn := props n
    have hNext := props (n+1)
    refine ⟨hPn.1,hPn.2.1,hPn.2.2.1,hPn.2.2.2.1,hPn.2.2.2.2,?_⟩
    intro u hu
    have huLate : u ∈ Set.Ico late 0 :=
      ⟨hPn.2.2.1.1.le.trans hu.1,hu.2.trans hNext.2.2.1.2⟩
    have hBefore := hNext.2.2.2.2 u huLate hu.2
    rw [(hRadii.1 n).2.2] at hBefore
    exact hBefore
  · intro n m hnm
    exact source_firstCrossing_antitone_threshold hOriginal hε hLate hLate0 hBad hTerminal
      (hRadii.1 m).1 (hRadii.1 n).1 (hRadii.2.1 hnm)

end ExtensionPrinciple.Proofs
