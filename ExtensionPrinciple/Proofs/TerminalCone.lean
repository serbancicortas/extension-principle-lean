import ExtensionPrinciple.Proofs.TerminalConeConsequences

/-! Exact frozen P18 closure, latest TeX1720–1743. Every terminal estimate
is proved from original source data and the internally established P03 output.
No imported BV transport, continuation or uniqueness result is proved. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem terminalConeMassDecay_proved {ui : ℝ} {F : NullFields} :
    Internal.terminalConeMassDecay ui F := by
  intro hOriginal B _hB _hBlueshift hP03
  have hRatio := source_terminal_mass_ratio_tendsto_zero hOriginal hP03
  obtain ⟨ℓ,Λ,κ,hGeometry⟩ := hP03
  exact ⟨hRatio,
    source_terminal_linear_mass_tendsto_zero hOriginal hGeometry.1 hRatio,
    source_terminal_mu_tendsto_zero hOriginal hRatio,
    source_terminal_mass_antitoneOn hOriginal⟩

end ExtensionPrinciple.Proofs
