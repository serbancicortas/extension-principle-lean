import ExtensionPrinciple.Proofs.DyadicCrossingLimit
import ExtensionPrinciple.Proofs.EnvelopeCrossingMassBound

/-! The actual crossing radii are o(-u_n), latest TeX1874–1885.
The mass estimate and terminal limit are consumed from proved producers. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_dyadicCrossing_ratio_tendsto_zero {ui ε late b0 : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) (hb0 : 0 < b0)
    (hInitial : b0 < Internal.radiusEnvelope ui F ε late) :
    let un := fun n => Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n)
    Tendsto (fun n => Internal.dyadicRadius b0 n / (-un n)) atTop (nhds 0) := by
  let un := fun n => Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n)
  have hCross := source_dyadicCrossing_basic_properties
    hOriginal hε hLate hLate0 hBad hTerminal hb0 hInitial
  have hRadii := dyadicRadius_properties hb0
  have hTimes := source_dyadicCrossing_tendsto_zero
    hOriginal hε hLate hLate0 hBad hTerminal hb0 hInitial
  have hWithin : Tendsto un atTop (Internal.endpointFilter ui) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTimes
      (Eventually.of_forall (fun n =>
        ⟨hLate.trans_lt (hCross.1 n).2.2.1.1,(hCross.1 n).2.2.1.2⟩))
  have hMass := hTerminal.2.1.comp hWithin
  have hUpper : Tendsto (fun n => (2/ε)*(F.m (un n) 0/(-un n))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hMass
  apply tendsto_const_nhds.squeeze' hUpper
  · exact Eventually.of_forall (fun n =>
      div_nonneg (hRadii.1 n).1.le (neg_nonneg.mpr (hCross.1 n).2.2.1.2.le))
  · apply Eventually.of_forall
    intro n
    have hBound := source_firstCrossing_mass_bound hOriginal hε hLate hLate0 hBad hTerminal
      (hRadii.1 n).1 ((hRadii.1 n).2.1.trans_lt hInitial)
    calc
      Internal.dyadicRadius b0 n / (-un n) ≤ (2*F.m (un n) 0/ε)/(-un n) :=
        div_le_div_of_nonneg_right hBound (neg_nonneg.mpr (hCross.1 n).2.2.1.2.le)
      _ = (2/ε)*(F.m (un n) 0/(-un n)) := by ring

end ExtensionPrinciple.Proofs
