import ExtensionPrinciple.Proofs.DomainCalculus

/-! P03 compact initial lower bound. Source: latest TeX lines 456–462.
The positive constant is produced from source continuity and untrapped signs,
not assumed as an additional initial-data estimate. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_initial_oneMinusMu_uniform_lower_bound {ui : ℝ} {F : NullFields}
    (hui : ui < 0)
    (hSource : Internal.SourceSolution (originalTriangle ui) F) :
    ∃ κ0 : ℝ, 0 < κ0 ∧
      ∀ v ∈ Set.Icc ui 0, κ0 ≤ 1 - mu F ui v := by
  have hPoints : ∀ v ∈ Set.Icc ui 0, (ui, v) ∈ (originalTriangle ui).points := by
    intro v hv
    exact (originalTriangle_mem_iff ui (ui, v)).mpr
      ⟨le_rfl, hv.1, hui, hv.2⟩
  have hCont : ContinuousOn (fun v => 1 - mu F ui v) (Set.Icc ui 0) := by
    have hMu : ContinuousOn (fun v => mu F ui v) (Set.Icc ui 0) :=
      hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
    exact continuousOn_const.sub hMu
  have hNonempty : (Set.Icc ui (0 : ℝ)).Nonempty := ⟨ui, le_rfl, hui.le⟩
  obtain ⟨v0, hv0, hMin⟩ := isCompact_Icc.exists_isMinOn hNonempty hCont
  exact ⟨1 - mu F ui v0,
    sub_pos.mpr (hSource.2.2.1 (ui, v0) (hPoints v0 hv0)).2.2.2,
    fun v hv => hMin hv⟩

end ExtensionPrinciple.Proofs
