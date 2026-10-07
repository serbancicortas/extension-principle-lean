import ExtensionPrinciple.Proofs.DomainCalculus

/-! C¹ restriction to characteristic slices and radial identities from source laws. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem C1On_uSlice {D : TriangleDomain} {f : ScalarField}
    (hf : C1On D f) (v : ℝ) :
    ContDiffOn ℝ 1 (fun u => f u v) (D.uSlice v) := by
  change ContDiffOn ℝ 1 (fun p : Point => f p.1 p.2) D.points at hf
  change ContDiffOn ℝ 1 (fun u =>
    (fun p : Point => f p.1 p.2) (u, v)) (D.uSlice v)
  exact hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu => hu

theorem C1On_vSlice {D : TriangleDomain} {f : ScalarField}
    (hf : C1On D f) (u : ℝ) :
    ContDiffOn ℝ 1 (fun v => f u v) (D.vSlice u) := by
  change ContDiffOn ℝ 1 (fun p : Point => f p.1 p.2) D.points at hf
  change ContDiffOn ℝ 1 (fun v =>
    (fun p : Point => f p.1 p.2) (u, v)) (D.vSlice u)
  exact hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun v hv => hv

theorem source_ratios_C1On {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) :
    C1On D (scalarRatio F) ∧ C1On D (alphaRatio F) := by
  rcases hSource with ⟨⟨hLambda, _, hPhi, hTheta, _⟩, _, hSigns, _⟩
  have hLambda' : ContDiffOn ℝ 1
      (fun p : Point => F.lambda p.1 p.2) D.points := hLambda
  have hPhi' : ContDiffOn ℝ 1
      (fun p : Point => F.phi p.1 p.2) D.points := hPhi
  have hTheta' : ContDiffOn ℝ 1
      (fun p : Point => F.theta p.1 p.2) D.points := hTheta
  have hLambdaNe : ∀ p ∈ D.points, F.lambda p.1 p.2 ≠ 0 := by
    intro p hp
    exact ne_of_gt (hSigns p hp).1
  constructor
  · change ContDiffOn ℝ 1
      (fun p : Point => F.theta p.1 p.2 / F.lambda p.1 p.2) D.points
    exact hTheta'.div hLambda' hLambdaNe
  · have hAlpha : ContDiffOn ℝ 1
        (fun p : Point =>
          (F.lambda p.1 p.2 * F.phi p.1 p.2 + F.theta p.1 p.2)) D.points :=
      hLambda'.mul hPhi' |>.add hTheta'
    change ContDiffOn ℝ 1
      (fun p : Point =>
        (F.lambda p.1 p.2 * F.phi p.1 p.2 + F.theta p.1 p.2) /
          F.lambda p.1 p.2) D.points
    exact hAlpha.div hLambda' hLambdaNe

theorem offAxis_vSlice_eq_Icc {D : TriangleDomain} {p : Point}
    (hp : p ∈ D.offAxis) :
    D.vSlice p.1 = Set.Icc p.1 D.endpoint := by
  have hpD := hp.1
  rcases hp with ⟨_, _⟩
  cases hFuture : D.future with
  | punctured =>
      have hp' : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧
          p.1 < D.endpoint ∧ p.2 ≤ D.endpoint := by
        simpa [TriangleDomain.points, hFuture] using hpD
      rcases hp' with ⟨hInitial, _, hEndpoint, _⟩
      ext v
      simp [TriangleDomain.vSlice, TriangleDomain.points, hFuture,
        hInitial, hEndpoint]
  | closed =>
      have hp' : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧
          p.1 ≤ D.endpoint ∧ p.2 ≤ D.endpoint := by
        simpa [TriangleDomain.points, hFuture] using hpD
      rcases hp' with ⟨hInitial, _, hEndpoint, _⟩
      ext v
      simp [TriangleDomain.vSlice, TriangleDomain.points, hFuture,
        hInitial, hEndpoint]

theorem offAxis_vSlice_uniqueDiffOn {D : TriangleDomain} {p : Point}
    (hp : p ∈ D.offAxis) : UniqueDiffOn ℝ (D.vSlice p.1) := by
  have hpD := hp.1
  have hSlice := offAxis_vSlice_eq_Icc hp
  rcases hp with ⟨_, hOff⟩
  have hULt : p.1 < D.endpoint := by
    cases hFuture : D.future with
    | punctured =>
        have hp' : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧
            p.1 < D.endpoint ∧ p.2 ≤ D.endpoint := by
          simpa [TriangleDomain.points, hFuture] using hpD
        exact hp'.2.2.1
    | closed =>
        have hp' : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧
            p.1 ≤ D.endpoint ∧ p.2 ≤ D.endpoint := by
          simpa [TriangleDomain.points, hFuture] using hpD
        exact lt_of_lt_of_le hOff hp'.2.2.2
  rw [hSlice]
  exact uniqueDiffOn_Icc hULt

theorem source_radial_phi_identity {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    F.r p.1 p.2 * radialDerivative D F F.phi p.1 p.2 =
      scalarRatio F p.1 p.2 := by
  have hpPoints : p ∈ D.points := hp.1
  have hpv : p.2 ∈ D.vSlice p.1 := hpPoints
  have hUnique := offAxis_vSlice_uniqueDiffOn hp
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, hScalarV, _, _, _, _, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, _, _, _⟩
  have hRadius := hCentre.2.2.2.2 p hp
  have hScalar := hScalarV p hp
  have hDerivative := hScalar.derivWithin (hUnique p.2 hpv)
  change F.r p.1 p.2 *
      (derivWithin (F.phi p.1) (D.vSlice p.1) p.2 /
        F.lambda p.1 p.2) = _
  rw [hDerivative]
  dsimp [scalarRatio]
  field_simp [ne_of_gt hRadius, ne_of_gt hLambda]

theorem source_radial_nu_identity {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    radialDerivative D F F.nu p.1 p.2 =
      mu F p.1 p.2 * F.nu p.1 p.2 /
        ((1 - mu F p.1 p.2) * F.r p.1 p.2) := by
  have hpPoints : p ∈ D.points := hp.1
  have hpv : p.2 ∈ D.vSlice p.1 := hpPoints
  have hUnique := offAxis_vSlice_uniqueDiffOn hp
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, hNuV, _, _, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, _, _, hMu⟩
  have hRadius := hCentre.2.2.2.2 p hp
  have hOneMinus : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMu
  have hNu := hNuV p hp
  have hDerivative := hNu.derivWithin (hUnique p.2 hpv)
  change derivWithin (F.nu p.1) (D.vSlice p.1) p.2 /
      F.lambda p.1 p.2 = _
  rw [hDerivative]
  dsimp [radialDerivative, focusingCoefficient]
  field_simp [ne_of_gt hLambda, ne_of_gt hRadius, ne_of_gt hOneMinus]

theorem source_weightedScalarRatio_identity {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    F.r p.1 p.2 * radialDerivative D F (scalarRatio F) p.1 p.2 =
      weightedAlphaDerivative D F p.1 p.2 - scalarRatio F p.1 p.2 := by
  have hpPoints : p ∈ D.points := hp.1
  have hpv : p.2 ∈ D.vSlice p.1 := hpPoints
  have hUnique := offAxis_vSlice_uniqueDiffOn hp
  have hUniqueAt := hUnique p.2 hpv
  rcases source_ratios_C1On hSource with ⟨hTC1, hAC1⟩
  have hTSlice := C1On_vSlice hTC1 p.1
  have hASlice := C1On_vSlice hAC1 p.1
  have hTDerivative := (hTSlice.differentiableOn_one p.2 hpv).hasDerivWithinAt
  have hADerivative := (hASlice.differentiableOn_one p.2 hpv).hasDerivWithinAt
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, hScalarV, _, _, _, _, _, _⟩
  have hDecomp : ∀ v ∈ D.vSlice p.1,
      alphaRatio F p.1 v = F.phi p.1 v + scalarRatio F p.1 v := by
    intro v hv
    have hPoint : (p.1, v) ∈ D.points := hv
    have hLambdaPos := (hSigns (p.1, v) hPoint).1
    dsimp [alphaRatio, alpha, scalarRatio]
    field_simp [ne_of_gt hLambdaPos]
  have hDecompAt := hDecomp p.2 hpv
  have hPhiDerivative := hScalarV p hp
  have hSumDerivative := hPhiDerivative.add hTDerivative
  have hAFromSum := hSumDerivative.congr hDecomp hDecompAt
  have hDerivativeRelation :
      derivWithin (alphaRatio F p.1) (D.vSlice p.1) p.2 =
        F.theta p.1 p.2 / F.r p.1 p.2 +
          derivWithin (scalarRatio F p.1) (D.vSlice p.1) p.2 := by
    calc
      derivWithin (alphaRatio F p.1) (D.vSlice p.1) p.2 =
          derivWithin (alphaRatio F p.1) (D.vSlice p.1) p.2 :=
            hADerivative.derivWithin hUniqueAt
      _ = F.theta p.1 p.2 / F.r p.1 p.2 +
          derivWithin (scalarRatio F p.1) (D.vSlice p.1) p.2 :=
            hAFromSum.derivWithin hUniqueAt
  rcases hSigns p hpPoints with ⟨hLambda, _, _, _⟩
  have hRadius := hCentre.2.2.2.2 p hp
  change F.r p.1 p.2 *
      (derivWithin (scalarRatio F p.1) (D.vSlice p.1) p.2 /
        F.lambda p.1 p.2) =
      F.r p.1 p.2 *
        (derivWithin (alphaRatio F p.1) (D.vSlice p.1) p.2 /
          F.lambda p.1 p.2) - scalarRatio F p.1 p.2
  rw [hDerivativeRelation]
  dsimp [scalarRatio]
  field_simp [ne_of_gt hLambda, ne_of_gt hRadius]
  ring

end ExtensionPrinciple.Proofs
