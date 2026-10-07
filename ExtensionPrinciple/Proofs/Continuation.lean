import ExtensionPrinciple.Proofs.BVContinuationInput
import ExtensionPrinciple.Proofs.NormalizedSolutionRestriction
import ExtensionPrinciple.Proofs.NormalizedSolutionTranslation
import ExtensionPrinciple.Proofs.NormalizedDevelopmentUniqueness
import ExtensionPrinciple.Proofs.FieldLimitingFaceAgreement
import ExtensionPrinciple.Proofs.TranslationRoundtrip

/-! Assemble the explicit BV continuation inputs with the proved source
restrictions and agreement on the regular limiting face. Source: latest TeX
1924–1963. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The original solution continues to a strictly larger closed triangle,
with agreement on the actual intersection of the two source domains. -/
theorem continuation_proved
    {ui : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hDecay : MuDecay ui F)
    (hBV51 : BVContinuation51)
    (hBV31 : BVUniqueness31) :
    Continuation ui F := by
  obtain ⟨a0, w1, G, hC1Datum, _hPuncturedAlpha, hRestrictions,
    hW1, hLargeSolution, hLargeAlpha⟩ :=
    source_BVContinuation51_application hData hDecay hBV51
  have hInteriorAgreement := source_BVUniqueness31_past_interior_agreement
    hData hBV31 hC1Datum hRestrictions hW1 hLargeSolution hLargeAlpha
  have hF0Source : Internal.SourceSolution
      (puncturedTriangle 0 (-ui)) (translatedFields ui F) := by
    simpa only [translatedDomain_originalTriangle] using
      source_solution_translated ui hData.2.1
  have hLargeSource : Internal.SourceSolution (closedTriangle 0 w1) G := by
    rcases hLargeSolution with
      ⟨hLocalC1, _hBounds, hCentre, _hGauge, hSigns, hEquations, _hCompatibility⟩
    exact ⟨hLocalC1, hCentre, hSigns, hEquations⟩
  have hEndpointPositive : 0 < -ui := neg_pos.mpr hData.1
  have hPuncturedAgreement := source_fields_agree_on_punctured_limiting_face
    hEndpointPositive hW1 hF0Source hLargeSource hInteriorAgreement
  let w2 : ℝ := ((-ui) + w1) / 2
  have hW2Lower : -ui < w2 := by
    dsimp [w2]
    linarith
  have hW2Upper : w2 < w1 := by
    dsimp [w2]
    linarith
  have hW2Nonneg : 0 ≤ w2 := (lt_trans hEndpointPositive hW2Lower).le
  let δ : ℝ := w2 + ui
  have hDeltaPositive : 0 < δ := by
    dsimp [δ]
    linarith
  have hRestricted := normalized_closedTriangle_restrict
    hW2Nonneg hW2Upper.le hLargeSolution hLargeAlpha
  let Gback : NullFields := translatedFields (-ui) G
  have hDomainBack : translatedDomain (-ui) (closedTriangle 0 w2) =
      closedTriangle ui δ := by
    simp [translatedDomain, closedTriangle, δ]
  have hBackSolution : NormalizedC1Solution ui (closedTriangle ui δ) Gback := by
    have hTranslated := normalizedC1Solution_translated
      (a := 0) (c := -ui) hRestricted.1
    simpa only [Gback, hDomainBack, sub_neg_eq_add, zero_add] using hTranslated
  have hOriginalAgreement :
      FieldsAgreeOn F Gback (originalTriangle ui).points := by
    intro p hp
    let p0 : Point := (p.1 - ui, p.2 - ui)
    have hShiftedOriginal : shiftPoint ui p0 ∈ (originalTriangle ui).points := by
      simpa only [p0, shiftPoint, sub_add_cancel] using hp
    have hTranslatedDomain :
        p0 ∈ (translatedDomain ui (originalTriangle ui)).points :=
      (translatedDomain_points_iff ui (originalTriangle ui) p0).2 hShiftedOriginal
    have hChartPoint : p0 ∈ (puncturedTriangle 0 (-ui)).points := by
      simpa only [translatedDomain_originalTriangle] using hTranslatedDomain
    have hChartValues := hPuncturedAgreement p0 hChartPoint
    have hBackValues :
        values (translatedFields (-ui) (translatedFields ui F)) p.1 p.2 =
          values (translatedFields (-ui) G) p.1 p.2 := by
      simpa only [values, translatedFields, translatedField, p0, sub_add_cancel,
        sub_eq_add_neg] using hChartValues
    calc
      values F p.1 p.2 =
          values (translatedFields (-ui) (translatedFields ui F)) p.1 p.2 := by
            rw [translatedFields_roundtrip ui F]
      _ = values (translatedFields (-ui) G) p.1 p.2 := hBackValues
      _ = values Gback p.1 p.2 := rfl
  refine ⟨δ, hDeltaPositive, Gback, hBackSolution, ?_⟩
  intro p hp
  exact hOriginalAgreement p hp.1

end ExtensionPrinciple.Proofs
