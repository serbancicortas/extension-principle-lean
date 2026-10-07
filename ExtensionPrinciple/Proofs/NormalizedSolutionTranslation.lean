import ExtensionPrinciple.Proofs.SourceTranslation
import ExtensionPrinciple.Proofs.ConformalRecovery
import ExtensionPrinciple.Proofs.DomainTranslation

/-! Translation of a normalized source solution to a simultaneously shifted
triangle and field representative. Source: latest TeX 1941–1945, 1962–1963.
The pointwise BV bounds and initial gauge are transported on their actual
translated domains; the conformal compatibility follows from the translated
untrapped signs. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- A normalized solution remains normalized under the literal coordinate
translation; no field is rescaled. -/
theorem normalizedC1Solution_translated
    {a c : ℝ} {D : TriangleDomain} {G : NullFields}
    (hSolution : NormalizedC1Solution a D G) :
    NormalizedC1Solution (a - c) (translatedDomain c D) (translatedFields c G) := by
  rcases hSolution with
    ⟨hLocal, hBounds, hCentre, hGauge, hSigns, hEquations, _hCompatibility⟩
  have hSource : Internal.SourceSolution D G :=
    ⟨hLocal, hCentre, hSigns, hEquations⟩
  have hTranslatedSource := source_solution_translated c hSource
  rcases hTranslatedSource with
    ⟨hLocalTranslated, hCentreTranslated, hSignsTranslated, hEquationsTranslated⟩
  have hBoundsTranslated :
      BVC1ClassBounds (translatedDomain c D) (translatedFields c G) := by
    rcases hBounds with
      ⟨⟨lowerNu, hNu⟩, ⟨lowerLambda, hLowerLambda, hLambda⟩⟩
    refine ⟨⟨lowerNu, ?_⟩, ⟨lowerLambda, hLowerLambda, ?_⟩⟩
    · intro p hp
      change lowerNu ≤ G.nu (p.1 + c) (p.2 + c)
      exact hNu (shiftPoint c p) ((translatedDomain_points_iff c D p).mp hp)
    · intro p hp
      change lowerLambda ≤ G.lambda (p.1 + c) (p.2 + c)
      exact hLambda (shiftPoint c p) ((translatedDomain_points_iff c D p).mp hp)
  have hGaugeTranslated :
      InitialGauge (a - c) (translatedDomain c D) (translatedFields c G) := by
    constructor
    · change D.initial - c = a - c
      rw [hGauge.1]
    · intro V hV
      change V ∈ (translatedDomain c D).vSlice ((translatedDomain c D).initial) at hV
      have hOld : V + c ∈ D.initialLabels := by
        change V + c ∈ D.vSlice D.initial
        have hShifted :=
          (translatedDomain_vSlice_iff c D (D.initial - c) V).mp
            (by simpa [translatedDomain] using hV)
        simpa only [sub_add_cancel] using hShifted
      have hTrace := hGauge.2 (V + c) hOld
      constructor
      · change G.r ((a - c) + c) (V + c) = (V - (a - c)) / 2
        rw [sub_add_cancel]
        calc
          G.r a (V + c) = ((V + c) - a) / 2 := hTrace.1
          _ = (V - (a - c)) / 2 := by ring
      · change G.lambda ((a - c) + c) (V + c) = 1 / 2
        rw [sub_add_cancel]
        exact hTrace.2
  exact ⟨hLocalTranslated, hBoundsTranslated, hCentreTranslated,
    hGaugeTranslated, hSignsTranslated, hEquationsTranslated,
    conformalCompatibility_of_untrappedSigns hSignsTranslated⟩

end ExtensionPrinciple.Proofs
