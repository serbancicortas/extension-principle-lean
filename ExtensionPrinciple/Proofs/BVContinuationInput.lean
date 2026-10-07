import ExtensionPrinciple.Proofs.NormalizedClosedRestrictions
import ExtensionPrinciple.Proofs.DomainTranslation
import ExtensionPrinciple.Proofs.BasicCalculus

/-! Source-facing preparation for the imported BV continuation theorem.
Latest TeX 1924–1957. The BV theorem remains an explicit input; this module
proves the translation and source restrictions needed to apply it. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Mass decay on the original punctured triangle gives the small-mass
hypothesis on the normalized translated past triangle. The cutoff is chosen
strictly between the translated decay threshold and the endpoint, including
when the original threshold equals `ui`. -/
theorem muDecay_translated_pastTriangleSmallness
    {ui : ℝ} {F : NullFields} (hui : ui < 0) (hDecay : MuDecay ui F) :
    PastTriangleSmallness (-ui) (translatedFields ui F) := by
  intro ε hε
  obtain ⟨a, haLower, haUpper, hSmall⟩ := hDecay ε hε
  let aCut : ℝ := ((a - ui) + (-ui)) / 2
  have hLowerShift : 0 ≤ a - ui := sub_nonneg.mpr haLower
  have hUpperShift : a - ui < -ui := by linarith
  have hCutBounds : 0 < aCut ∧ aCut < -ui ∧ a - ui < aCut := by
    dsimp [aCut]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨aCut, hCutBounds.1, hCutBounds.2.1, ?_⟩
  intro U V hCutU hUV hV
  have hAOriginal : a < U + ui := by
    dsimp [aCut] at hCutU
    linarith
  have hPoint : (U + ui, V + ui) ∈ (originalTriangle ui).points := by
    apply (originalTriangle_mem_iff ui (U + ui, V + ui)).mpr
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  have hMass := hSmall (U + ui) (V + ui) hPoint hAOriginal
  simpa only [mu_translatedFields] using hMass

/-- Apply the explicitly supplied BV Theorem 5.1 to the translated solution.
The datum `a0` is shared by the punctured source, every smaller closed
restriction, and the returned larger closed development. -/
theorem source_BVContinuation51_application
    {ui : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hDecay : MuDecay ui F)
    (hBV51 : BVContinuation51) :
    ∃ (a0 : ℝ → ℝ) (w1 : ℝ) (G : NullFields),
      C1DatumOnHalfLine a0 ∧
      HasInitialAlpha (puncturedTriangle 0 (-ui)) (translatedFields ui F) a0 ∧
      (∀ w : ℝ, 0 < w → w < -ui →
        NormalizedC1Solution 0 (closedTriangle 0 w) (translatedFields ui F) ∧
        HasInitialAlpha (closedTriangle 0 w) (translatedFields ui F) a0) ∧
      -ui < w1 ∧
      NormalizedC1Solution 0 (closedTriangle 0 w1) G ∧
      HasInitialAlpha (closedTriangle 0 w1) G a0 := by
  have hEndpointPositive : 0 < -ui := neg_pos.mpr hData.1
  obtain ⟨a0, hC1Datum, hInitialAlpha, hRestrictions⟩ :=
    source_normalized_closed_restrictions hData
  have hSmall := muDecay_translated_pastTriangleSmallness hData.1 hDecay
  obtain ⟨w1, hw1, G, hDevelopment, hDevelopmentAlpha⟩ :=
    hBV51 (-ui) a0 (translatedFields ui F) hEndpointPositive
      hC1Datum hInitialAlpha (fun w hw hwUpper => (hRestrictions w hw hwUpper).1) hSmall
  exact ⟨a0, w1, G, hC1Datum, hInitialAlpha, hRestrictions,
    hw1, hDevelopment, hDevelopmentAlpha⟩

end ExtensionPrinciple.Proofs
