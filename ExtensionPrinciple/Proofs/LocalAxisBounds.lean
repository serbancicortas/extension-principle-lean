import ExtensionPrinciple.Proofs.RadialCalculus

/-! Local derivative bounds on compact closed subtriangles of the original domain. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem originalTriangle_slice_derivWithin_eq_fderivWithin
    {ui : ℝ} {f : ScalarField} (hf : C1On (originalTriangle ui) f)
    {p : Point} (hp : p ∈ (originalTriangle ui).points) :
    derivWithin (f p.1) ((originalTriangle ui).vSlice p.1) p.2 =
      fderivWithin ℝ (fun q : Point => f q.1 q.2)
        (originalTriangle ui).points p (0, 1) := by
  have hpU : p.1 < 0 := hp.2.2.1
  have hSlice := originalTriangle_vSlice_eq_Icc ui p.1 hp.1 hp.2.2.1
  have hUnique : UniqueDiffOn ℝ ((originalTriangle ui).vSlice p.1) := by
    rw [hSlice]
    exact uniqueDiffOn_Icc hpU
  have hpUnique := hUnique p.2 hp
  have hJoint : DifferentiableOn ℝ
      (fun q : Point => f q.1 q.2) (originalTriangle ui).points :=
    hf.differentiableOn_one
  have hJointDeriv := hJoint p hp
  have hCurve : HasDerivWithinAt (fun v : ℝ => (p.1, v)) (0, 1)
      ((originalTriangle ui).vSlice p.1) p.2 := by
    have hCurveAt : HasDerivAt (fun v : ℝ => (p.1, v)) (0, 1) p.2 := by
      simpa using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact hCurveAt.hasDerivWithinAt
  have hMaps : Set.MapsTo (fun v : ℝ => (p.1, v))
      ((originalTriangle ui).vSlice p.1) (originalTriangle ui).points := by
    intro v hv
    exact hv
  have hComp := hJointDeriv.hasFDerivWithinAt.comp_hasDerivWithinAt
    p.2 hCurve hMaps
  have hCompDeriv := hComp.derivWithin hpUnique
  simpa [Function.comp_def] using hCompDeriv

theorem originalTriangle_fderivWithin_vertical_bound
    {ui b : ℝ} {f : ScalarField} (hui : ui ≤ b) (hb0 : b < 0)
    (hf : C1On (originalTriangle ui) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (closedTriangle ui b).points,
      |fderivWithin ℝ (fun q : Point => f q.1 q.2)
        (originalTriangle ui).points p (0, 1)| ≤ C := by
  let K := (closedTriangle ui b).points
  let Q := (originalTriangle ui).points
  have hCompact : IsCompact K := closedTriangle_points_compact ui b
  have hSub : K ⊆ Q := closedTriangle_subset_originalTriangle hb0
  have hNonempty : K.Nonempty := by
    refine ⟨(ui, ui), ?_⟩
    simp [K, TriangleDomain.points, closedTriangle, hui]
  have hUnique : UniqueDiffOn ℝ Q := originalTriangle_points_uniqueDiffOn (lt_of_le_of_lt hui hb0)
  have hFDerivCont : ContinuousOn
      (fderivWithin ℝ (fun q : Point => f q.1 q.2) Q) Q :=
    hf.continuousOn_fderivWithin hUnique (by norm_num)
  have hVerticalCont : ContinuousOn
      (fun p : Point => fderivWithin ℝ (fun q : Point => f q.1 q.2) Q p (0, 1)) Q := by
    exact hFDerivCont.clm_apply continuousOn_const
  have hEvalCont := hVerticalCont.mono hSub
  have hAbsCont : ContinuousOn
      (fun p : Point => |fderivWithin ℝ (fun q : Point => f q.1 q.2) Q p (0, 1)|) K :=
    continuous_abs.comp_continuousOn hEvalCont
  obtain ⟨pmax, hpmax, hmax⟩ := hCompact.exists_isMaxOn hNonempty hAbsCont
  refine ⟨|fderivWithin ℝ (fun q : Point => f q.1 q.2) Q pmax (0, 1)| + 1,
    by positivity, ?_⟩
  intro p hp
  have hpBound := hmax hp
  dsimp at hpBound
  dsimp [K, Q] at hp hpmax ⊢
  linarith

theorem source_closedTriangle_radialDerivative_bound
    {ui b : ℝ} {F : NullFields} {f : ScalarField}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ b) (hb0 : b < 0)
    (hf : C1On (originalTriangle ui) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (closedTriangle ui b).points,
      |radialDerivative (originalTriangle ui) F f p.1 p.2| ≤ C := by
  obtain ⟨M, hMpos, hM⟩ :=
    originalTriangle_fderivWithin_vertical_bound hui hb0 hf
  obtain ⟨_, ⟨ell, hellPos, hell⟩⟩ :=
    source_closedTriangle_BVC1ClassBounds hSource hui hb0
  refine ⟨M / ell, div_pos hMpos hellPos, ?_⟩
  intro p hp
  have hpQ : p ∈ (originalTriangle ui).points :=
    closedTriangle_subset_originalTriangle hb0 hp
  have hDeriv := originalTriangle_slice_derivWithin_eq_fderivWithin hf hpQ
  have hLambdaPos := (hSource.2.2.1 p hpQ).1
  have hLambdaLower := hell p hp
  change |derivWithin (f p.1) ((originalTriangle ui).vSlice p.1) p.2 /
      F.lambda p.1 p.2| ≤ M / ell
  rw [hDeriv, abs_div, abs_of_pos hLambdaPos,
    div_le_div_iff₀ hLambdaPos hellPos]
  calc
    |fderivWithin ℝ (fun q : Point => f q.1 q.2)
        (originalTriangle ui).points p (0, 1)| * ell ≤ M * ell :=
      mul_le_mul_of_nonneg_right (hM p hp) (le_of_lt hellPos)
    _ ≤ M * F.lambda p.1 p.2 :=
      mul_le_mul_of_nonneg_left hLambdaLower (le_of_lt hMpos)

theorem source_closedTriangle_scalarRatio_O_radius
    {ui b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ b) (hb0 : b < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (closedTriangle ui b).points,
      |scalarRatio F p.1 p.2| ≤ C * F.r p.1 p.2 := by
  have hSourceOriginal := hSource
  rcases hSource with ⟨hC1, hCentre, _, _⟩
  obtain ⟨C, hCpos, hDerivative⟩ :=
    source_closedTriangle_radialDerivative_bound hSourceOriginal hui hb0 hC1.2.2.1
  refine ⟨C, hCpos, ?_⟩
  intro p hp
  have hpQ : p ∈ (originalTriangle ui).points :=
    closedTriangle_subset_originalTriangle hb0 hp
  change ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ b ∧ p.2 ≤ b at hp
  rcases lt_or_eq_of_le hp.2.1 with huv | huv
  · have hpOff : p ∈ (originalTriangle ui).offAxis := ⟨hpQ, huv⟩
    have hRadius := hCentre.2.2.2.2 p hpOff
    have hIdentity := source_radial_phi_identity hSourceOriginal hpOff
    rw [← hIdentity, abs_mul, abs_of_pos hRadius]
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left (hDerivative p hp) (le_of_lt hRadius))
  · rcases p with ⟨u, v⟩
    dsimp at hpQ huv ⊢
    rw [← huv] at hpQ ⊢
    have hAxisPoint : (u, u) ∈ (originalTriangle ui).points := hpQ
    rcases hCentre.2.2.2.1 u hAxisPoint with ⟨hRadius, _, hTheta, _⟩
    simp [scalarRatio, hTheta, hRadius]

theorem source_closedTriangle_weightedAlphaDerivative_O_radius
    {ui b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ b) (hb0 : b < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (closedTriangle ui b).points,
      |weightedAlphaDerivative (originalTriangle ui) F p.1 p.2| ≤
        C * F.r p.1 p.2 := by
  have hSourceOriginal := hSource
  rcases hSource with ⟨hC1, hCentre, _, _⟩
  obtain ⟨C, hCpos, hDerivative⟩ :=
    source_closedTriangle_radialDerivative_bound hSourceOriginal hui hb0
      (source_ratios_C1On hSourceOriginal).2
  refine ⟨C, hCpos, ?_⟩
  intro p hp
  have hpQ : p ∈ (originalTriangle ui).points :=
    closedTriangle_subset_originalTriangle hb0 hp
  change ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ b ∧ p.2 ≤ b at hp
  rcases lt_or_eq_of_le hp.2.1 with huv | huv
  · have hpOff : p ∈ (originalTriangle ui).offAxis := ⟨hpQ, huv⟩
    have hRadius := hCentre.2.2.2.2 p hpOff
    have hRadiusDeriv := hDerivative p hp
    change |F.r p.1 p.2 *
      radialDerivative (originalTriangle ui) F (alphaRatio F) p.1 p.2| ≤
        C * F.r p.1 p.2
    rw [abs_mul, abs_of_pos hRadius]
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hRadiusDeriv (le_of_lt hRadius))
  · rcases p with ⟨u, v⟩
    dsimp at hpQ huv ⊢
    rw [← huv] at hpQ ⊢
    have hAxisPoint : (u, u) ∈ (originalTriangle ui).points := hpQ
    have hRadius := hCentre.2.2.2.1 u hAxisPoint |>.1
    simp [weightedAlphaDerivative, hRadius]

end ExtensionPrinciple.Proofs
