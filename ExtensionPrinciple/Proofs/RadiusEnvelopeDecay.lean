import ExtensionPrinciple.Proofs.RadiusEnvelopeBounds

/-! The source envelope is o(-u) from its certified mass upper bound and
P18 terminal mass decay, latest TeX1834–1840. The bounds and limit are
internal predecessor outputs, not extra assumptions of the frozen roots. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_radiusEnvelope_linear_decay {ui ε late : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) :
    Tendsto (fun u => Internal.radiusEnvelope ui F ε u/(-u))
      (Internal.endpointFilter late) (𝓝 0) := by
  have hMlate : Tendsto (fun u => F.m u 0/(-u)) (Internal.endpointFilter late) (𝓝 0) :=
    hTerminal.2.1.mono_left (nhdsWithin_mono 0 (Set.Ioo_subset_Ioo hLate le_rfl))
  have hUpper : Tendsto (fun u => (2/ε)*(F.m u 0/(-u)))
      (Internal.endpointFilter late) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hMlate
  apply tendsto_const_nhds.squeeze' hUpper
  · filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨_,_,hPos,_⟩ := source_radiusEnvelope_positive_bounded
      hOriginal hε ⟨hLate.trans hu.1.le,hu.2⟩ hBad
    exact div_nonneg hPos.le (neg_nonneg.mpr hu.2.le)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨_,_,_,hBound⟩ := source_radiusEnvelope_positive_bounded
      hOriginal hε ⟨hLate.trans hu.1.le,hu.2⟩ hBad
    calc
      Internal.radiusEnvelope ui F ε u/(-u) ≤ (2*F.m u 0/ε)/(-u) :=
        div_le_div_of_nonneg_right hBound (neg_nonneg.mpr hu.2.le)
      _ = (2/ε)*(F.m u 0/(-u)) := by ring

end ExtensionPrinciple.Proofs
