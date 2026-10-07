import ExtensionPrinciple.Proofs.RadiusEnvelopeDecay

/-! The envelope vanishes at the terminal face and its literal sublevel sets
are nonempty and bounded below. Source correspondence: bounded-blueshift-
extension.tex, lines 1859–1868. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- Convert the proved linear envelope decay into convergence of the envelope
itself, using `u → 0` on the same punctured endpoint filter. -/
theorem source_radiusEnvelope_tendsto_zero
    {ui ε late : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε)
    (hLate : ui ≤ late) (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hTerminal : Internal.TerminalMassConclusion ui F) :
    Tendsto (fun u => Internal.radiusEnvelope ui F ε u)
      (Internal.endpointFilter late) (𝓝 0) := by
  have hRatio :=
    source_radiusEnvelope_linear_decay hOriginal hε hLate hBad hTerminal
  have hId : Tendsto (fun u : ℝ => u)
      (Internal.endpointFilter late) (𝓝 0) := nhdsWithin_le_nhds
  have hNeg : Tendsto (fun u : ℝ => -u)
      (Internal.endpointFilter late) (𝓝 0) := by
    simpa only [zero_sub, neg_zero] using
      (tendsto_const_nhds.sub hId :
        Tendsto (fun u : ℝ => (0 : ℝ) - u)
          (Internal.endpointFilter late) (𝓝 (0 - 0)))
  have hProduct := hRatio.mul hNeg
  have hEq : (fun u => Internal.radiusEnvelope ui F ε u) =ᶠ[
      Internal.endpointFilter late]
      (fun u => (Internal.radiusEnvelope ui F ε u / (-u)) * (-u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u < 0 := hu.2
    rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hu0))]
  rw [tendsto_congr' hEq]
  simpa using hProduct

/-- A positive threshold is crossed on the late half-open interval; the
crossing set is bounded below by its literal left endpoint. -/
theorem source_crossingSet_nonempty_bddBelow
    {ui ε late b : ℝ} {F : NullFields}
    (hLate : late < 0) (hb : 0 < b)
    (hEnvelope : Tendsto (fun u => Internal.radiusEnvelope ui F ε u)
      (Internal.endpointFilter late) (𝓝 0)) :
    (Internal.crossingSet ui F ε late b).Nonempty ∧
      BddBelow (Internal.crossingSet ui F ε late b) := by
  haveI : NeBot (Internal.endpointFilter late) := by
    change NeBot (𝓝[Set.Ioo late 0] 0)
    exact right_nhdsWithin_Ioo_neBot hLate
  have hSmall : ∀ᶠ u in Internal.endpointFilter late,
      Internal.radiusEnvelope ui F ε u < b :=
    hEnvelope.eventually (Iio_mem_nhds hb)
  have hDomain : ∀ᶠ u in Internal.endpointFilter late,
      u ∈ Set.Ioo late 0 := self_mem_nhdsWithin
  obtain ⟨u, huDomain, huSmall⟩ := (hDomain.and hSmall).exists
  refine ⟨⟨u, ?_⟩, ?_⟩
  · change u ∈ Set.Ico late 0 ∧ Internal.radiusEnvelope ui F ε u ≤ b
    exact ⟨⟨huDomain.1.le, huDomain.2⟩, huSmall.le⟩
  · refine ⟨late, ?_⟩
    intro x hx
    change x ∈ Set.Ico late 0 ∧ Internal.radiusEnvelope ui F ε x ≤ b at hx
    exact hx.1.1

end ExtensionPrinciple.Proofs
