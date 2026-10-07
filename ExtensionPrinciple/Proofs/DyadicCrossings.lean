import ExtensionPrinciple.Proofs.DyadicCrossingRatioLimit
import ExtensionPrinciple.Proofs.DyadicLongIntervals

/-! The complete internally proved dyadic-crossing packet, latest TeX1859–1885.
This consumes actual crossing producers, never a new root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_dyadicCrossing_conclusion {ui ε late b0 : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) (hb0 : 0 < b0)
    (hInitial : b0 < Internal.radiusEnvelope ui F ε late) :
    Internal.DyadicCrossingConclusion ui F ε late b0 := by
  have hBasic := source_dyadicCrossing_basic_properties
    hOriginal hε hLate hLate0 hBad hTerminal hb0 hInitial
  have hTimes := source_dyadicCrossing_tendsto_zero
    hOriginal hε hLate hLate0 hBad hTerminal hb0 hInitial
  have hRatio := source_dyadicCrossing_ratio_tendsto_zero
    hOriginal hε hLate hLate0 hBad hTerminal hb0 hInitial
  refine ⟨hBasic.1,hBasic.2,hTimes,hRatio,?_⟩
  intro T hT
  exact exists_dyadic_long_interval hb0 hT _
    (fun n => (hBasic.1 n).2.2.1.2) hTimes hRatio

end ExtensionPrinciple.Proofs
