import ExtensionPrinciple.Proofs.EnvelopeCrossingExistence
import ExtensionPrinciple.Proofs.RadiusEnvelopeRightContinuity
import ExtensionPrinciple.Proofs.RightContinuousThresholdCrossing

/-! Attained literal first envelope crossing, latest TeX1859–1874.
Every analytic and certification premise of the generic infimum lemma is
produced from the source and already proved P18 conclusion here. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_firstCrossing_properties {ui ε late b : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) (hb : 0 < b)
    (hInitial : b < Internal.radiusEnvelope ui F ε late) :
    (Internal.crossingSet ui F ε late b).Nonempty ∧
    BddBelow (Internal.crossingSet ui F ε late b) ∧
    Internal.firstCrossing ui F ε late b ∈ Set.Ioo late 0 ∧
    Internal.radiusEnvelope ui F ε (Internal.firstCrossing ui F ε late b) ≤ b ∧
    ∀ u ∈ Set.Ico late 0, u < Internal.firstCrossing ui F ε late b →
      b < Internal.radiusEnvelope ui F ε u := by
  have hEnvelope := source_radiusEnvelope_tendsto_zero hOriginal hε hLate hBad hTerminal
  obtain ⟨hNonempty,hBdd⟩ := source_crossingSet_nonempty_bddBelow hLate0 hb hEnvelope
  have hInf := right_continuous_threshold_infimum hNonempty
    (fun u hu => source_radiusEnvelope_right_continuous hOriginal hε hLate hBad hu) hInitial
  exact ⟨hNonempty,hBdd,⟨hInf.1,hInf.2.1⟩,hInf.2.2.1,hInf.2.2.2⟩

end ExtensionPrinciple.Proofs
