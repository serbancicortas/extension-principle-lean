import ExtensionPrinciple.Proofs.BVContinuationInput

/-! BV characteristic uniqueness on each strict interior closed triangle.
Source: latest TeX lines 1959–1961. The limiting future face is excluded;
no agreement on that face or boundary continuity is asserted here. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On every strict interior part of the normalized punctured triangle, the
original translated solution agrees with the larger BV development. -/
theorem source_BVUniqueness31_past_interior_agreement
    {ui : ℝ} {F : NullFields} {a0 : ℝ → ℝ} {w1 : ℝ} {G : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV31 : BVUniqueness31)
    (hC1Datum : C1DatumOnHalfLine a0)
    (hRestrictions : ∀ w : ℝ, 0 < w → w < -ui →
      NormalizedC1Solution 0 (closedTriangle 0 w) (translatedFields ui F) ∧
        HasInitialAlpha (closedTriangle 0 w) (translatedFields ui F) a0)
    (hw1 : -ui < w1)
    (hLargeSolution : NormalizedC1Solution 0 (closedTriangle 0 w1) G)
    (hLargeAlpha : HasInitialAlpha (closedTriangle 0 w1) G a0) :
    FieldsAgreeOn (translatedFields ui F) G
      {p : Point | p ∈ (puncturedTriangle 0 (-ui)).points ∧ p.2 < -ui} := by
  have hvstarPositive : 0 < -ui := neg_pos.mpr hData.1
  intro p hp
  rcases p with ⟨U, V⟩
  rcases hp with ⟨hpPunctured, hVStrict⟩
  have hCoordinates : 0 ≤ U ∧ U ≤ V ∧ U < -ui ∧ V ≤ -ui := by
    simpa only [TriangleDomain.points, puncturedTriangle, Set.mem_setOf_eq] using hpPunctured
  let w : ℝ := (V + (-ui)) / 2
  have hWPositive : 0 < w := by
    dsimp [w]
    have hVNonneg : 0 ≤ V := le_trans hCoordinates.1 hCoordinates.2.1
    linarith
  have hVW : V < w := by
    dsimp [w]
    linarith [hVStrict]
  have hWUpper : w < -ui := by
    dsimp [w]
    linarith [hVStrict]
  have hW1 : w < w1 := hWUpper.trans hw1
  obtain ⟨hSmallSolution, hSmallAlpha⟩ := hRestrictions w hWPositive hWUpper
  have hW1Positive : 0 < w1 := lt_trans hvstarPositive hw1
  have hSmallAdmissible : AdmissibleDevelopmentDomain 0 (closedTriangle 0 w) :=
    ⟨w, hWPositive, rfl⟩
  have hLargeAdmissible : AdmissibleDevelopmentDomain 0 (closedTriangle 0 w1) :=
    ⟨w1, hW1Positive, rfl⟩
  have hAgreement := hBV31 (closedTriangle 0 w) (closedTriangle 0 w1)
    (translatedFields ui F) G a0 hSmallAdmissible hLargeAdmissible hC1Datum
    hSmallSolution hLargeSolution hSmallAlpha hLargeAlpha
  have hSmallPoint : (U, V) ∈ (closedTriangle 0 w).points := by
    simp only [TriangleDomain.points, closedTriangle]
    exact ⟨hCoordinates.1, hCoordinates.2.1,
      hCoordinates.2.1.trans hVW.le, hVW.le⟩
  have hLargePoint : (U, V) ∈ (closedTriangle 0 w1).points := by
    simp only [TriangleDomain.points, closedTriangle] at hSmallPoint ⊢
    exact ⟨hSmallPoint.1, hSmallPoint.2.1,
      le_trans hSmallPoint.2.2.1 hW1.le,
      le_trans hSmallPoint.2.2.2 hW1.le⟩
  exact hAgreement (U, V) ⟨hSmallPoint, hLargePoint⟩

end ExtensionPrinciple.Proofs
