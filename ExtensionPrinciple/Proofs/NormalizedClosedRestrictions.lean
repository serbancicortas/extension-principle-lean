import ExtensionPrinciple.Proofs.ConformalRecovery
import ExtensionPrinciple.Proofs.InitialDataTranslation
import ExtensionPrinciple.Proofs.DomainRestriction

/-! P24: normalized source solutions on every smaller closed triangle.
Source: latest TeX lines 86–98 and 1931–1951. Compactness bounds are taken
from the existing compact-restriction producer on each actual closed domain;
they are not hypotheses on the original punctured solution. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_normalized_closed_restrictions
    {ui : ℝ} {F : NullFields} (hData : Internal.OriginalData ui F) :
    ∃ a0 : ℝ → ℝ,
      C1DatumOnHalfLine a0 ∧
      HasInitialAlpha (puncturedTriangle 0 (-ui)) (translatedFields ui F) a0 ∧
      ∀ w : ℝ, 0 < w → w < -ui →
        NormalizedC1Solution 0 (closedTriangle 0 w) (translatedFields ui F) ∧
        HasInitialAlpha (closedTriangle 0 w) (translatedFields ui F) a0 := by
  obtain ⟨hUi, hPuncturedSource, hPuncturedGauge,
    a0, hC1Datum, hPuncturedAlpha⟩ := initialDataExtension_proved hData
  refine ⟨a0, hC1Datum, hPuncturedAlpha, ?_⟩
  intro w hwPos hwUpper
  let Eold := closedTriangle ui (ui + w)
  have hEndpoint : ui + w < 0 := by linarith
  have hInitial : ui ≤ ui + w := by linarith
  have hDomain : translatedDomain ui Eold = closedTriangle 0 w := by
    simp [Eold, translatedDomain, closedTriangle]
  have hOldInOriginal : Eold.points ⊆ (originalTriangle ui).points :=
    closedTriangle_subset_originalTriangle hEndpoint
  have hBoundsOld : BVC1ClassBounds Eold F :=
    source_closedTriangle_BVC1ClassBounds hData.2.1 hInitial hEndpoint
  have hClosedInPunctured :
      (closedTriangle 0 w).points ⊆ (puncturedTriangle 0 (-ui)).points := by
    intro p hp
    have hpTranslated : p ∈ (translatedDomain ui Eold).points := by
      rw [hDomain]
      exact hp
    have hpOld := (translatedDomain_points_iff ui Eold p).mp hpTranslated
    have hpOriginal : shiftPoint ui p ∈ (originalTriangle ui).points :=
      hOldInOriginal hpOld
    have hpTranslatedOriginal :
        p ∈ (translatedDomain ui (originalTriangle ui)).points :=
      (translatedDomain_points_iff ui (originalTriangle ui) p).mpr hpOriginal
    simpa only [translatedDomain_originalTriangle] using hpTranslatedOriginal
  have hClosedSource :
      Internal.SourceSolution (closedTriangle 0 w) (translatedFields ui F) :=
    source_solution_restrict hClosedInPunctured hPuncturedSource
  have hBounds :
      BVC1ClassBounds (closedTriangle 0 w) (translatedFields ui F) := by
    rcases hBoundsOld with ⟨⟨lowerNu, hNu⟩, ⟨lowerLambda, hLambdaPos, hLambda⟩⟩
    refine ⟨⟨lowerNu, ?_⟩, ⟨lowerLambda, hLambdaPos, ?_⟩⟩
    · intro p hp
      have hpTranslated : p ∈ (translatedDomain ui Eold).points := by
        rw [hDomain]
        exact hp
      have hpOld := (translatedDomain_points_iff ui Eold p).mp hpTranslated
      simpa [translatedFields, translatedField, shiftPoint] using hNu (shiftPoint ui p) hpOld
    · intro p hp
      have hpTranslated : p ∈ (translatedDomain ui Eold).points := by
        rw [hDomain]
        exact hp
      have hpOld := (translatedDomain_points_iff ui Eold p).mp hpTranslated
      simpa [translatedFields, translatedField, shiftPoint] using
        hLambda (shiftPoint ui p) hpOld
  have hGauge : InitialGauge 0 (closedTriangle 0 w) (translatedFields ui F) := by
    refine ⟨rfl, ?_⟩
    intro v hv
    exact hPuncturedGauge.2 v ((domain_vSlice_subset hClosedInPunctured 0) hv)
  have hAlpha : HasInitialAlpha (closedTriangle 0 w) (translatedFields ui F) a0 := by
    intro v hv
    exact hPuncturedAlpha v ((domain_vSlice_subset hClosedInPunctured 0) hv)
  rcases hClosedSource with ⟨hLocalC1, hCentre, hSigns, hEquations⟩
  have hCompatibility := conformalCompatibility_of_untrappedSigns hSigns
  exact ⟨⟨hLocalC1, hBounds, hCentre, hGauge, hSigns, hEquations,
    hCompatibility⟩, hAlpha⟩

end ExtensionPrinciple.Proofs
