import ExtensionPrinciple.Internal.CylinderSelection

/-! Logical threshold extraction for failure of full-triangle mass-ratio decay.
Source correspondence: bounded-blueshift-extension.tex, lines 1823–1834.
This is only a quantifier argument from the frozen `MuDecay` and
`ArbitrarilyLateBadPoints` predicates; it uses no geometric cone estimates. -/

namespace ExtensionPrinciple.Proofs

/-- If terminal decay fails, then every prescribed positive upper threshold
contains a smaller positive threshold exceeded at arbitrarily late outgoing
times. -/
theorem source_nondecay_arbitrarily_late_bad_points
    {ui eta : ℝ} {F : NullFields}
    (_hUi0 : ui < 0)
    (hFailure : ¬ MuDecay ui F)
    (hEta : 0 < eta) :
    ∃ ε : ℝ, 0 < ε ∧ ε < eta ∧
      Internal.ArbitrarilyLateBadPoints ui F ε := by
  change ¬ (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ui ≤ a ∧ a < 0 ∧
    ∀ u v : ℝ, (u, v) ∈ (originalTriangle ui).points → a < u →
      mu F u v < ε) at hFailure
  push Not at hFailure
  rcases hFailure with ⟨δ, hδpos, hBad⟩
  let ε : ℝ := min (eta / 2) (δ / 2)
  have hEtaHalf : 0 < eta / 2 := by linarith
  have hDeltaHalf : 0 < δ / 2 := by linarith
  have hEpsPos : 0 < ε := by
    dsimp [ε]
    exact lt_min hEtaHalf hDeltaHalf
  have hEpsEta : ε < eta := by
    dsimp [ε]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hEpsDelta : ε < δ := by
    dsimp [ε]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨ε, hEpsPos, hEpsEta, ?_⟩
  intro a hua ha0
  obtain ⟨u, v, hPoint, hLate, hDeltaMu⟩ := hBad a hua ha0
  exact ⟨u, v, hPoint, hLate, lt_of_lt_of_le hEpsDelta hDeltaMu⟩

end ExtensionPrinciple.Proofs
