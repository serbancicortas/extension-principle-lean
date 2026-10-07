import ExtensionPrinciple.Proofs.BasicCalculus

/-! Elementary mass consequences of the frozen primitive system.
Imported BV transport identities are not used here. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem massULaw_rhs_nonpos {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    HasDerivWithinAt (fun u => F.m u p.2)
        ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
          (2 * F.nu p.1 p.2))
        ((originalTriangle ui).uSlice p.2) p.1 ∧
      (1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (2 * F.nu p.1 p.2) ≤ 0 := by
  have hpPoints : p ∈ (originalTriangle ui).points := hp.1
  rcases hSource with ⟨_, _, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, _, hMassU, _, _, _⟩
  rcases hSigns p hpPoints with ⟨_, hNu, _, hMu⟩
  have hNumerator : 0 ≤
      (1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt hMu)) (sq_nonneg _)
  have hDenominator : 2 * F.nu p.1 p.2 < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) hNu
  exact ⟨hMassU p hp,
    div_nonpos_of_nonneg_of_nonpos hNumerator (le_of_lt hDenominator)⟩

theorem massVLaw_rhs_nonneg {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    HasDerivWithinAt (F.m p.1)
        ((1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
          (2 * F.lambda p.1 p.2))
        ((originalTriangle ui).vSlice p.1) p.2 ∧
      0 ≤ (1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
        (2 * F.lambda p.1 p.2) := by
  have hpPoints : p ∈ (originalTriangle ui).points := hp.1
  rcases hSource with ⟨_, _, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, _, _, hMassV, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, _, _, hMu⟩
  have hNumerator : 0 ≤
      (1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt hMu)) (sq_nonneg _)
  have hDenominator : 0 < 2 * F.lambda p.1 p.2 :=
    mul_pos (by norm_num) hLambda
  exact ⟨hMassV p hp, div_nonneg hNumerator (le_of_lt hDenominator)⟩

theorem massRadialDerivative_eq {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    radialDerivative (originalTriangle ui) F F.m p.1 p.2 =
      (1 - mu F p.1 p.2) * (scalarRatio F p.1 p.2) ^ 2 / 2 := by
  have hpPoints : p ∈ (originalTriangle ui).points := hp.1
  rcases (originalTriangle_offAxis_mem_iff ui p).mp hp with
    ⟨hui, huv, hv0⟩
  have hu0 : p.1 < 0 := lt_of_lt_of_le huv hv0
  rcases hSource with ⟨_, _, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, _, _, _, hMassV, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, _, _, _⟩
  have hMassVAt := hMassV p hp
  rw [originalTriangle_vSlice_eq_Icc ui p.1 hui hu0] at hMassVAt
  have hDerivative := hMassVAt.derivWithin
    ((uniqueDiffOn_Icc hu0 p.2 ⟨le_of_lt huv, hv0⟩))
  change derivWithin (F.m p.1) ((originalTriangle ui).vSlice p.1) p.2 /
      F.lambda p.1 p.2 = _
  rw [originalTriangle_vSlice_eq_Icc ui p.1 hui hu0]
  rw [hDerivative]
  dsimp [scalarRatio]
  field_simp [ne_of_gt hLambda]

theorem source_mass_continuousOn_vSegment {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    ContinuousOn (F.m u) (Set.Icc u 0) := by
  have hJoint := hSource.2.1.2.1
  refine hJoint.comp (continuousOn_const.prodMk continuousOn_id) ?_
  intro v hv
  exact (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui, hv.1, hu0, hv.2⟩

theorem source_mass_continuousOn_uSegment {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ a) (hb0 : b < 0) (hbv : b ≤ v)
    (hv0 : v ≤ 0) :
    ContinuousOn (fun u => F.m u v) (Set.Icc a b) := by
  have hJoint := hSource.2.1.2.1
  refine hJoint.comp (continuousOn_id.prodMk continuousOn_const) ?_
  intro u hu
  exact (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui.trans hu.1, hu.2.trans hbv, lt_of_le_of_lt hu.2 hb0, hv0⟩

theorem radius_outgoing_strictMonoOn {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    StrictMonoOn (F.r u) (Set.Icc u 0) := by
  have hCont := source_radius_continuousOn_vSegment hSource hui hu0
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (D := Set.Icc u 0) (f' := fun v => F.lambda u v)
    (convex_Icc u 0) hCont ?_ ?_
  · intro v hv
    have hv' : v ∈ Set.Ioo u 0 := by simpa [interior_Icc] using hv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
        ⟨hui, hv'.1, le_of_lt hv'.2⟩
    rcases hSource with ⟨_, _, _, hEquations⟩
    rcases hEquations with ⟨_, hRadiusV, _, _, _, _, _, _, _, _⟩
    have hWithin := hRadiusV (u, v) hp.1
    rw [originalTriangle_vSlice_eq_Icc ui u hui hu0] at hWithin
    have hDeriv := hWithin.mono
      (s := interior (Set.Icc u 0)) interior_subset
    exact hDeriv
  · intro v hv
    have hv' : v ∈ Set.Ioo u 0 := by simpa [interior_Icc] using hv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
        ⟨hui, hv'.1, le_of_lt hv'.2⟩
    have hPoints : (u, v) ∈ (originalTriangle ui).points := hp.1
    rcases hSource with ⟨_, _, hSigns, _⟩
    exact (hSigns (u, v) hPoints).1

set_option linter.unusedVariables false in
theorem radius_incoming_strictAntiOn {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ a) (_hab : a ≤ b) (hbv : b ≤ v) (hv0 : v ≤ 0)
    (hb0 : b < 0) :
    StrictAntiOn (fun u => F.r u v) (Set.Icc a b) := by
  have hCont := source_radius_continuousOn_uSegment hSource hui hb0 hbv hv0
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (D := Set.Icc a b) (f' := fun u => F.nu u v)
    (convex_Icc a b) hCont ?_ ?_
  · intro u hu
    have hu' : u ∈ Set.Ioo a b := by simpa [interior_Icc] using hu
    have hui' : ui ≤ u := hui.trans hu'.1.le
    have huv : u < v := lt_of_lt_of_le hu'.2 hbv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui', huv, hv0⟩
    rcases hSource with ⟨_, _, _, hEquations⟩
    rcases hEquations with ⟨hRadiusU, _, _, _, _, _, _, _, _, _⟩
    have hWithin := hRadiusU (u, v) hp.1
    have hRestrict := hWithin.mono (s := Set.Icc a b) (by
      intro x hx
      exact (originalTriangle_uSlice_mem_iff ui v x hv0).mpr
        ⟨hui.trans hx.1, hx.2.trans hbv,
          lt_of_le_of_lt hx.2 hb0⟩)
    exact hRestrict.mono (s := interior (Set.Icc a b)) interior_subset
  · intro u hu
    have hu' : u ∈ Set.Ioo a b := by simpa [interior_Icc] using hu
    have hp : (u, v) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (u, v)).mpr
        ⟨hui.trans hu'.1.le, hu'.2.le.trans hbv,
          lt_trans hu'.2 hb0, hv0⟩
    rcases hSource with ⟨_, _, hSigns, _⟩
    exact (hSigns (u, v) hp).2.1

theorem mass_outgoing_monotoneOn {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    MonotoneOn (F.m u) (Set.Icc u 0) := by
  have hCont := source_mass_continuousOn_vSegment hSource hui hu0
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (D := Set.Icc u 0)
    (f' := fun v => (1 - mu F u v) * (F.theta u v) ^ 2 /
      (2 * F.lambda u v))
    (convex_Icc u 0) hCont ?_ ?_
  · intro v hv
    have hv' : v ∈ Set.Ioo u 0 := by simpa [interior_Icc] using hv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
        ⟨hui, hv'.1, le_of_lt hv'.2⟩
    have hWithin := (massVLaw_rhs_nonneg hSource hp).1
    rw [originalTriangle_vSlice_eq_Icc ui u hui hu0] at hWithin
    exact hWithin.mono
      (s := interior (Set.Icc u 0)) interior_subset
  · intro v hv
    have hv' : v ∈ Set.Ioo u 0 := by simpa [interior_Icc] using hv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
        ⟨hui, hv'.1, le_of_lt hv'.2⟩
    exact (massVLaw_rhs_nonneg hSource hp).2

set_option linter.unusedVariables false in
theorem mass_incoming_antitoneOn {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hv0 : v ≤ 0)
    (hb0 : b < 0) :
    AntitoneOn (fun u => F.m u v) (Set.Icc a b) := by
  have hCont := source_mass_continuousOn_uSegment hSource hui hb0 hbv hv0
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (D := Set.Icc a b)
    (f' := fun u => (1 - mu F u v) * (F.zeta u v) ^ 2 /
      (2 * F.nu u v))
    (convex_Icc a b) hCont ?_ ?_
  · intro u hu
    have hu' : u ∈ Set.Ioo a b := by simpa [interior_Icc] using hu
    have hui' : ui ≤ u := hui.trans hu'.1.le
    have huv : u < v := lt_of_lt_of_le hu'.2 hbv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui', huv, hv0⟩
    have hWithin := (massULaw_rhs_nonpos hSource hp).1
    have hRestrict := hWithin.mono (s := Set.Icc a b) (by
      intro x hx
      exact (originalTriangle_uSlice_mem_iff ui v x hv0).mpr
        ⟨hui.trans hx.1, hx.2.trans hbv,
          lt_of_le_of_lt hx.2 hb0⟩)
    exact hRestrict.mono (s := interior (Set.Icc a b)) interior_subset
  · intro u hu
    have hu' : u ∈ Set.Ioo a b := by simpa [interior_Icc] using hu
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
        ⟨hui.trans hu'.1.le, lt_of_lt_of_le hu'.2 hbv, hv0⟩
    exact (massULaw_rhs_nonpos hSource hp).2

theorem mu_eq_mass_ratio_on {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).points) :
    mu F p.1 p.2 = 2 * F.m p.1 p.2 / F.r p.1 p.2 := by
  rcases p with ⟨u, v⟩
  by_cases huv : u = v
  · subst v
    rcases hSource with ⟨_, hCentre, _, _⟩
    rcases hCentre.2.2.2.1 u hp with ⟨hr, hm, _, _⟩
    simp [mu, hr, hm]
  · simp [mu, huv]

theorem muULaw_from_source {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    HasDerivWithinAt (fun u => mu F u p.2)
      ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (F.nu p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.nu p.1 p.2 / F.r p.1 p.2)
      ((originalTriangle ui).uSlice p.2) p.1 := by
  have hpPoints : p ∈ (originalTriangle ui).points := hp.1
  have hEq : ∀ s ∈ (originalTriangle ui).uSlice p.2,
      mu F s p.2 = 2 * F.m s p.2 / F.r s p.2 := by
    intro s hs
    change (s, p.2) ∈ (originalTriangle ui).points at hs
    exact mu_eq_mass_ratio_on hSource hs
  have hEqAt := mu_eq_mass_ratio_on hSource hpPoints
  have hMuRatio := mu_eq_mass_ratio_on hSource hpPoints
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨hRadiusU, _, _, _, _, _, hMassU, _, _, _⟩
  rcases hSigns p hpPoints with ⟨_, hNu, _, _⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hMass := hMassU p hp
  have hRadius := hRadiusU p hpPoints
  have hQuot := (hMass.const_mul 2).div hRadius (ne_of_gt hRadiusPos)
  have hMu := hQuot.congr hEq hEqAt
  have hDerivativeValue :
      (2 * ((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (2 * F.nu p.1 p.2)) * F.r p.1 p.2 -
        2 * F.m p.1 p.2 * F.nu p.1 p.2) / (F.r p.1 p.2) ^ 2 =
      (1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
        (F.nu p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.nu p.1 p.2 / F.r p.1 p.2 := by
    rw [hMuRatio]
    field_simp [ne_of_gt hRadiusPos, ne_of_lt hNu]
  rw [hDerivativeValue] at hMu
  exact hMu

theorem muVLaw_from_source {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    HasDerivWithinAt (fun v => mu F p.1 v)
      ((1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
        (F.lambda p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.lambda p.1 p.2 / F.r p.1 p.2)
      ((originalTriangle ui).vSlice p.1) p.2 := by
  have hpPoints : p ∈ (originalTriangle ui).points := hp.1
  have hEq : ∀ v ∈ (originalTriangle ui).vSlice p.1,
      mu F p.1 v = 2 * F.m p.1 v / F.r p.1 v := by
    intro v hv
    change (p.1, v) ∈ (originalTriangle ui).points at hv
    exact mu_eq_mass_ratio_on hSource hv
  have hEqAt := mu_eq_mass_ratio_on hSource hpPoints
  have hMuRatio := mu_eq_mass_ratio_on hSource hpPoints
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, hRadiusV, _, _, _, _, _, hMassV, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambda, _, _, _⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hMass := hMassV p hp
  have hRadius := hRadiusV p hpPoints
  have hQuot := (hMass.const_mul 2).div hRadius (ne_of_gt hRadiusPos)
  have hMu := hQuot.congr hEq hEqAt
  have hDerivativeValue :
      (2 * ((1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
        (2 * F.lambda p.1 p.2)) * F.r p.1 p.2 -
        2 * F.m p.1 p.2 * F.lambda p.1 p.2) / (F.r p.1 p.2) ^ 2 =
      (1 - mu F p.1 p.2) * (F.theta p.1 p.2) ^ 2 /
        (F.lambda p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.lambda p.1 p.2 / F.r p.1 p.2 := by
    rw [hMuRatio]
    field_simp [ne_of_gt hRadiusPos, ne_of_gt hLambda]
  rw [hDerivativeValue] at hMu
  exact hMu

theorem logOneSubMuULaw_from_source {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis) :
    HasDerivWithinAt (fun s => Real.log (1 - mu F s p.2))
      (-(F.zeta p.1 p.2) ^ 2 /
          (F.nu p.1 p.2 * F.r p.1 p.2) +
        mu F p.1 p.2 * F.nu p.1 p.2 /
          ((1 - mu F p.1 p.2) * F.r p.1 p.2))
      ((originalTriangle ui).uSlice p.2) p.1 := by
  have hMuU := muULaw_from_source hSource hp
  have hpPoints : p ∈ (originalTriangle ui).points := hp.1
  rcases hSource with ⟨_, hCentre, hSigns, _⟩
  rcases hSigns p hpPoints with ⟨_, hNu, _, hMu⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hOnePos : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMu
  have hOneSub := (HasDerivWithinAt.const_sub (1 : ℝ) hMuU)
  have hLog := hOneSub.log (ne_of_gt hOnePos)
  have hLogValue :
      -((1 - mu F p.1 p.2) * (F.zeta p.1 p.2) ^ 2 /
          (F.nu p.1 p.2 * F.r p.1 p.2) -
        mu F p.1 p.2 * F.nu p.1 p.2 / F.r p.1 p.2) /
        (1 - mu F p.1 p.2) =
      -(F.zeta p.1 p.2) ^ 2 /
          (F.nu p.1 p.2 * F.r p.1 p.2) +
        mu F p.1 p.2 * F.nu p.1 p.2 /
          ((1 - mu F p.1 p.2) * F.r p.1 p.2) := by
    field_simp [ne_of_gt hRadiusPos, ne_of_lt hNu, ne_of_gt hOnePos]
    ring
  rw [hLogValue] at hLog
  exact hLog

end ExtensionPrinciple.Proofs
