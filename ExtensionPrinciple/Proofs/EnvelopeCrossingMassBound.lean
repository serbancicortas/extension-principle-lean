import ExtensionPrinciple.Proofs.EnvelopeFirstCrossing
import ExtensionPrinciple.Proofs.RadiusEnvelopeBounds

/-! Continuity at the regular first-crossing point supplies the mass bound.
Latest TeX 1874–1879. No left continuity of the envelope is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_firstCrossing_mass_bound {ui ε late b : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hLate0 : late < 0) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) (hb : 0 < b)
    (hInitial : b < Internal.radiusEnvelope ui F ε late) :
    b ≤ 2 * F.m (Internal.firstCrossing ui F ε late b) 0 / ε := by
  let x := Internal.firstCrossing ui F ε late b
  have hProps := source_firstCrossing_properties hOriginal hε hLate hLate0 hBad hTerminal hb hInitial
  have hx : x ∈ Set.Ioo late 0 := hProps.2.2.1
  have hMass : ContinuousOn (fun u => F.m u 0) (Set.Icc late x) := by
    refine hOriginal.2.1.2.1.2.1.comp
      (continuousOn_id.prodMk continuousOn_const) ?_
    intro u hu
    exact (originalTriangle_mem_iff ui (u,0)).mpr
      ⟨hLate.trans hu.1,(hu.2.trans hx.2.le),hu.2.trans_lt hx.2,le_rfl⟩
  have hLimit : Tendsto (fun u => 2 * F.m u 0 / ε)
      (nhdsWithin x (Set.Ioo late x)) (nhds (2 * F.m x 0 / ε)) := by
    have hAt := (hMass x ⟨hx.1.le,le_rfl⟩).mono Set.Ioo_subset_Icc_self
    exact (tendsto_const_nhds.mul hAt).div_const ε
  have : NeBot (nhdsWithin x (Set.Ioo late x)) := right_nhdsWithin_Ioo_neBot hx.1
  apply ge_of_tendsto hLimit
  filter_upwards [self_mem_nhdsWithin] with u hu
  have huLate : u ∈ Set.Ico late 0 := ⟨hu.1.le,hu.2.trans hx.2⟩
  have hAbove := hProps.2.2.2.2 u huLate hu.2
  have hUpper := (source_radiusEnvelope_positive_bounded hOriginal hε
    ⟨hLate.trans hu.1.le,hu.2.trans hx.2⟩ hBad).2.2.2
  exact hAbove.le.trans hUpper

end ExtensionPrinciple.Proofs
