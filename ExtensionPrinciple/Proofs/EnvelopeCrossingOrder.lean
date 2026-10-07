import ExtensionPrinciple.Proofs.EnvelopeFirstCrossing

/-! Ordering and forward persistence of actual first envelope crossings,
latest TeX1861–1874. Certified literal infima and source envelope monotonicity
supply both properties; crossing times need not be distinct. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_firstCrossing_antitone_threshold {ui ε late b1 b2 : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hOrder : b1 ≤ b2) :
    Internal.firstCrossing ui F ε late b2 ≤ Internal.firstCrossing ui F ε late b1 := by
  have hEnvelope := source_radiusEnvelope_tendsto_zero hOriginal hε hLate hBad hTerminal
  have hLarge := source_crossingSet_nonempty_bddBelow hLate0 hb2 hEnvelope
  have hSmall := source_crossingSet_nonempty_bddBelow hLate0 hb1 hEnvelope
  change sInf (Internal.crossingSet ui F ε late b2) ≤
    sInf (Internal.crossingSet ui F ε late b1)
  apply csInf_le_csInf hLarge.2 hSmall.1
  intro x hx
  change x ∈ Set.Ico late 0 ∧ Internal.radiusEnvelope ui F ε x ≤ b1 at hx
  exact ⟨hx.1,hx.2.trans hOrder⟩

theorem source_firstCrossing_future_bound {ui ε late b u : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) (hb : 0 < b)
    (hInitial : b < Internal.radiusEnvelope ui F ε late)
    (hu : u ∈ Set.Ico (Internal.firstCrossing ui F ε late b) 0) :
    Internal.radiusEnvelope ui F ε u ≤ b := by
  have hProps := source_firstCrossing_properties hOriginal hε hLate hLate0 hBad hTerminal hb hInitial
  have hCross := hProps.2.2.1
  have hCrossOriginal : Internal.firstCrossing ui F ε late b ∈ Set.Ico ui 0 :=
    ⟨hLate.trans hCross.1.le,hCross.2⟩
  have huOriginal : u ∈ Set.Ico ui 0 := ⟨hCrossOriginal.1.trans hu.1,hu.2⟩
  exact (source_radiusEnvelope_antitoneOn hOriginal hε hBad
    hCrossOriginal huOriginal hu.1).trans hProps.2.2.2.1

end ExtensionPrinciple.Proofs
