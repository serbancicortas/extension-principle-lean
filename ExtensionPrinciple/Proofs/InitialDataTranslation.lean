import ExtensionPrinciple.Proofs.InitialDataExtension
import ExtensionPrinciple.Proofs.SourceTranslation

/-! P23 normalized initial data, latest TeX 1931–1945. Translation introduces
no rescaling, and the cutoff is constructed internally from the source C1 datum. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem original_initialGauge_translated {ui : ℝ} {F : NullFields}
    (hGauge : InitialGauge ui (originalTriangle ui) F) :
    InitialGauge 0 (puncturedTriangle 0 (-ui)) (translatedFields ui F) := by
  refine ⟨rfl, ?_⟩
  intro V hV
  change 0 ≤ 0 ∧ 0 ≤ V ∧ 0 < -ui ∧ V ≤ -ui at hV
  have hOld : V + ui ∈ (originalTriangle ui).initialLabels := by
    apply (originalTriangle_mem_iff ui (ui, V + ui)).mpr
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> linarith [hV.2.1, hV.2.2.1, hV.2.2.2]
  have hTrace := hGauge.2 (V + ui) hOld
  simpa [translatedFields, translatedField] using hTrace

/-- Complete P23 output consumed by smaller-triangle restriction and later BV
applications. The original source domain stays punctured at its endpoint. -/
theorem initialDataExtension_proved {ui : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F) :
    0 < -ui ∧
    Internal.SourceSolution (puncturedTriangle 0 (-ui)) (translatedFields ui F) ∧
    InitialGauge 0 (puncturedTriangle 0 (-ui)) (translatedFields ui F) ∧
    ∃ a0 : ℝ → ℝ, C1DatumOnHalfLine a0 ∧
      HasInitialAlpha (puncturedTriangle 0 (-ui)) (translatedFields ui F) a0 := by
  have hTranslated := source_solution_translated ui hData.2.1
  rw [translatedDomain_originalTriangle] at hTranslated
  obtain ⟨a0, hC1, hMatch⟩ := translated_initial_alpha_has_C1_datum hData.1 hData.2.2.2
  refine ⟨neg_pos.mpr hData.1, hTranslated,
    original_initialGauge_translated hData.2.2.1, a0, hC1, ?_⟩
  intro V hV
  change 0 ≤ 0 ∧ 0 ≤ V ∧ 0 < -ui ∧ V ≤ -ui at hV
  exact (hMatch V ⟨hV.2.1, hV.2.2.2⟩).symm

end ExtensionPrinciple.Proofs
