import ExtensionPrinciple.Proofs.GenericReducedIdentities

/-! Generic lapse and focusing expressions differentiated from source laws. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem log_oneMinusMu_uLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    HasDerivWithinAt (fun u => Real.log (1 - mu F u p.2))
      (- (F.zeta p.1 p.2) ^ 2 / (F.nu p.1 p.2 * F.r p.1 p.2) +
        mu F p.1 p.2 * F.nu p.1 p.2 /
          ((1 - mu F p.1 p.2) * F.r p.1 p.2))
      (D.uSlice p.2) p.1 := by
  have hpPoints : p ∈ D.points := hp.1
  have hSourceOriginal := hSource
  rcases hSource with ⟨_, hCentre, hSigns, _⟩
  rcases hSigns p hpPoints with ⟨_, hNu, _, hMu⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hOneMinus : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMu
  have hMuDerivative := mu_uLaw_from_source_on_domain
    hSourceOriginal hp
  have hOneDerivative := hMuDerivative.const_sub 1
  have hLogDerivative := hOneDerivative.log (ne_of_gt hOneMinus)
  have hDerivativeValue :
      - ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (F.nu p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.nu p.1 p.2 / F.r p.1 p.2) /
        (1 - mu F p.1 p.2) =
      - (F.zeta p.1 p.2) ^ 2 /
          (F.nu p.1 p.2 * F.r p.1 p.2) +
        mu F p.1 p.2 * F.nu p.1 p.2 /
          ((1 - mu F p.1 p.2) * F.r p.1 p.2) := by
    field_simp [ne_of_gt hRadiusPos, ne_of_lt hNu, ne_of_gt hOneMinus]
    ring
  rw [hDerivativeValue] at hLogDerivative
  exact hLogDerivative

theorem log_negNu_over_oneMinusMu_radialDerivative_on_domain
    {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    radialDerivative D F
      (fun u v => Real.log (-F.nu u v / (1 - mu F u v))) p.1 p.2 =
        (scalarRatio F p.1 p.2) ^ 2 / F.r p.1 p.2 := by
  have hpPoints : p ∈ D.points := hp.1
  have hpv : p.2 ∈ D.vSlice p.1 := hpPoints
  have hUnique := offAxis_vSlice_uniqueDiffOn hp
  have hUniqueAt := hUnique p.2 hpv
  have hSourceOriginal := hSource
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, hNuV, _, _, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, hNu, _, hMu⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hOneMinusPos : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMu
  have hNegNuPos : 0 < -F.nu p.1 p.2 := neg_pos.mpr hNu
  have hMuDerivative := mu_vLaw_from_source_on_domain hSourceOriginal hp
  have hNuDerivative := hNuV p hp
  have hNegNuDerivative := hNuDerivative.neg
  have hOneDerivative := hMuDerivative.const_sub 1
  have hQuotientDerivative := hNegNuDerivative.div hOneDerivative
    (ne_of_gt hOneMinusPos)
  have hLogDerivative := hQuotientDerivative.log
    (ne_of_gt (div_pos (by simpa using hNegNuPos) hOneMinusPos))
  have hDerivative := hLogDerivative.derivWithin hUniqueAt
  change derivWithin
      (fun v => Real.log (-F.nu p.1 v / (1 - mu F p.1 v)))
      (D.vSlice p.1) p.2 = _ at hDerivative
  change derivWithin
      (fun v => Real.log (-F.nu p.1 v / (1 - mu F p.1 v)))
      (D.vSlice p.1) p.2 / F.lambda p.1 p.2 = _
  rw [hDerivative]
  dsimp [focusingCoefficient, scalarRatio]
  field_simp [ne_of_gt hLambda, ne_of_lt hNu, ne_of_gt hRadiusPos,
    ne_of_gt hOneMinusPos]
  ring

theorem focusingRadialExpressionDerivative_on_domain
    {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    radialDerivative D F
      (fun u v => mu F u v * F.nu u v /
        ((1 - mu F u v) * F.r u v)) p.1 p.2 =
      F.nu p.1 p.2 /
        ((1 - mu F p.1 p.2) * (F.r p.1 p.2) ^ 2) *
        ((scalarRatio F p.1 p.2) ^ 2 - 2 * mu F p.1 p.2) := by
  have hpPoints : p ∈ D.points := hp.1
  have hpv : p.2 ∈ D.vSlice p.1 := hpPoints
  have hUnique := offAxis_vSlice_uniqueDiffOn hp
  have hUniqueAt := hUnique p.2 hpv
  have hSourceOriginal := hSource
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, hRadiusV, _, _, _, hNuV, _, _, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, hNu, _, hMu⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hOneMinusPos : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMu
  have hMuDerivative := mu_vLaw_from_source_on_domain hSourceOriginal hp
  have hNuDerivative := hNuV p hp
  have hRadiusDerivative := hRadiusV p hpPoints
  have hOneDerivative := hMuDerivative.const_sub 1
  have hNumeratorDerivative := hMuDerivative.mul hNuDerivative
  have hDenominatorDerivative := hOneDerivative.mul hRadiusDerivative
  have hQuotientDerivative := hNumeratorDerivative.div hDenominatorDerivative
    (ne_of_gt (mul_pos hOneMinusPos hRadiusPos))
  have hDerivative := hQuotientDerivative.derivWithin hUniqueAt
  change derivWithin
      (fun v => mu F p.1 v * F.nu p.1 v /
        ((1 - mu F p.1 v) * F.r p.1 v))
      (D.vSlice p.1) p.2 = _ at hDerivative
  change derivWithin
      (fun v => mu F p.1 v * F.nu p.1 v /
        ((1 - mu F p.1 v) * F.r p.1 v))
      (D.vSlice p.1) p.2 / F.lambda p.1 p.2 = _
  rw [hDerivative]
  dsimp [focusingCoefficient, scalarRatio]
  field_simp [ne_of_gt hLambda, ne_of_lt hNu, ne_of_gt hRadiusPos,
    ne_of_gt hOneMinusPos]
  ring

end ExtensionPrinciple.Proofs
