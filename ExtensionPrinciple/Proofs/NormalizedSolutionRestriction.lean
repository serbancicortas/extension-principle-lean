import ExtensionPrinciple.Proofs.DomainRestriction

/-! Restrict a normalized solution and its initial-alpha trace to a smaller
closed triangle. Source: latest TeX lines 1946–1963. The proof transports only
existing source data to the smaller actual domain; it assumes no new estimate. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem normalized_closedTriangle_restrict
    {w₁ w₂ : ℝ} {G : NullFields} {a0 : ℝ → ℝ}
    (hw₂ : 0 ≤ w₂) (hw₂₁ : w₂ ≤ w₁)
    (hSolution : NormalizedC1Solution 0 (closedTriangle 0 w₁) G)
    (hInitialAlpha : HasInitialAlpha (closedTriangle 0 w₁) G a0) :
    NormalizedC1Solution 0 (closedTriangle 0 w₂) G ∧
      HasInitialAlpha (closedTriangle 0 w₂) G a0 := by
  have hSubset : (closedTriangle 0 w₂).points ⊆ (closedTriangle 0 w₁).points := by
    intro p hp
    rcases p with ⟨u, v⟩
    simp only [TriangleDomain.points, closedTriangle] at hp ⊢
    exact ⟨hp.1, hp.2.1,
      ⟨le_trans hp.2.2.1 hw₂₁, le_trans hp.2.2.2 hw₂₁⟩⟩
  rcases hSolution with
    ⟨hLocalC1, hBounds, hCentre, hGauge, hSigns, hEquations, hCompatibility⟩
  have hSource : Internal.SourceSolution (closedTriangle 0 w₁) G :=
    ⟨hLocalC1, hCentre, hSigns, hEquations⟩
  rcases source_solution_restrict hSubset hSource with
    ⟨hLocalC1Small, hCentreSmall, hSignsSmall, hEquationsSmall⟩
  rcases hBounds with
    ⟨⟨lowerNu, hNuLower⟩, ⟨lowerLambda, hLowerLambda, hLambdaLower⟩⟩
  have hBoundsSmall : BVC1ClassBounds (closedTriangle 0 w₂) G := by
    refine ⟨⟨lowerNu, ?_⟩, ⟨lowerLambda, hLowerLambda, ?_⟩⟩
    · intro p hp
      exact hNuLower p (hSubset hp)
    · intro p hp
      exact hLambdaLower p (hSubset hp)
  have hGaugeSmall : InitialGauge 0 (closedTriangle 0 w₂) G := by
    refine ⟨rfl, ?_⟩
    intro v hv
    exact hGauge.2 v (domain_vSlice_subset hSubset 0 hv)
  have hCompatibilitySmall :
      ConformalCompatibility (closedTriangle 0 w₂) G := by
    rcases hCompatibility with ⟨hOmega, hMassCompatibility⟩
    exact ⟨(fun p hp => hOmega p (hSubset hp)),
      (fun p hp => hMassCompatibility p (domain_offAxis_subset hSubset hp))⟩
  have hInitialAlphaSmall : HasInitialAlpha (closedTriangle 0 w₂) G a0 := by
    intro v hv
    exact hInitialAlpha v (domain_vSlice_subset hSubset 0 hv)
  exact ⟨⟨hLocalC1Small, hBoundsSmall, hCentreSmall, hGaugeSmall,
    hSignsSmall, hEquationsSmall, hCompatibilitySmall⟩, hInitialAlphaSmall⟩

end ExtensionPrinciple.Proofs
