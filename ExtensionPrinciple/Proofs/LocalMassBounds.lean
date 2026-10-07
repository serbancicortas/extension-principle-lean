import ExtensionPrinciple.Proofs.LocalAxisBounds
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Local cubic control of the Hawking mass from the axis on compact triangles. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem mass_sub_radiusCube_antitoneOn_segment
    {ui b u v : ℝ} {F : NullFields} (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u ≤ v) (hbv : v ≤ b) (hb0 : b < 0)
    (CT : ℝ) (hCT : 0 ≤ CT)
    (hT : ∀ p ∈ (closedTriangle ui b).points,
      |scalarRatio F p.1 p.2| ≤ CT * F.r p.1 p.2) :
    AntitoneOn (fun x => F.m u x - (CT ^ 2 / 6) * (F.r u x) ^ 3)
      (Set.Icc u v) := by
  have hu0 : u < 0 := lt_of_le_of_lt huv (lt_of_le_of_lt hbv hb0)
  have hv0 : v ≤ 0 := le_of_lt (lt_of_le_of_lt hbv hb0)
  have hMassCont0 := source_mass_continuousOn_vSegment hSource hui hu0
  have hRadiusCont0 := source_radius_continuousOn_vSegment hSource hui hu0
  have hMassCont : ContinuousOn (F.m u) (Set.Icc u v) := hMassCont0.mono (by
    intro x hx
    exact ⟨hx.1, hx.2.trans (le_of_lt (lt_of_le_of_lt hbv hb0))⟩)
  have hRadiusCont : ContinuousOn (F.r u) (Set.Icc u v) := hRadiusCont0.mono (by
    intro x hx
    exact ⟨hx.1, hx.2.trans (le_of_lt (lt_of_le_of_lt hbv hb0))⟩)
  let K : ℝ := CT ^ 2 / 6
  let g : ℝ → ℝ := fun x => F.m u x - K * (F.r u x) ^ 3
  have hgCont : ContinuousOn g (Set.Icc u v) := by
    dsimp [g, K]
    exact hMassCont.sub (continuousOn_const.mul (hRadiusCont.pow 3))
  change AntitoneOn g (Set.Icc u v)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (D := Set.Icc u v)
    (f := g) (f' := fun x =>
      (1 - mu F u x) * (F.theta u x) ^ 2 / (2 * F.lambda u x) -
        (CT ^ 2 / 6) * (3 * (F.r u x) ^ 2 * F.lambda u x))
    (convex_Icc u v) hgCont ?_ ?_
  · intro x hx
    have hx' : x ∈ Set.Ioo u v := by simpa [interior_Icc] using hx
    have hpOff : (u, x) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, x)).mpr
        ⟨hui, hx'.1, le_trans hx'.2.le (le_trans hbv (le_of_lt hb0))⟩
    have hpQ : (u, x) ∈ (originalTriangle ui).points := hpOff.1
    have hxK : (u, x) ∈ (closedTriangle ui b).points := by
      change ui ≤ u ∧ u ≤ x ∧ u ≤ b ∧ x ≤ b
      exact ⟨hui, hx'.1.le, huv.trans hbv, hx'.2.le.trans hbv⟩
    rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
    rcases hEquations with ⟨_, hRadiusV, _, _, _, _, _, hMassV, _, _⟩
    have hLambdaPos := (hSigns (u, x) hpQ).1
    have hMuBounds := (hSigns (u, x) hpQ).2.2
    have hTBound := hT (u, x) hxK
    have hRadiusPos := hCentre.2.2.2.2 (u, x) hpOff
    have hRadiusWithin := hRadiusV (u, x) hpQ
    have hMassWithin := hMassV (u, x) hpOff
    have hSlice := originalTriangle_vSlice_eq_Icc ui u hui hu0
    have hSegSub : interior (Set.Icc u v) ⊆ (originalTriangle ui).vSlice u := by
      intro y hy
      have hyIcc : y ∈ Set.Icc u v := interior_subset hy
      rw [hSlice]
      exact ⟨hyIcc.1, hyIcc.2.trans (le_trans hbv (le_of_lt hb0))⟩
    have hRadiusVSeg := hRadiusWithin.mono hSegSub
    have hMassVSeg := hMassWithin.mono hSegSub
    have hRadiusCube := hRadiusVSeg.pow 3
    have hScaledCube := hRadiusCube.const_mul (CT ^ 2 / 6)
    have hGDeriv := hMassVSeg.sub hScaledCube
    have hGDeriv' : HasDerivWithinAt g
        ((1 - mu F u x) * (F.theta u x) ^ 2 / (2 * F.lambda u x) -
          (CT ^ 2 / 6) * (3 * (F.r u x) ^ 2 * F.lambda u x))
        (interior (Set.Icc u v)) x := by
      dsimp [g, K]
      convert hGDeriv using 1
    exact hGDeriv'
  · intro x hx
    have hx' : x ∈ Set.Ioo u v := by simpa [interior_Icc] using hx
    have hpOff : (u, x) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, x)).mpr
        ⟨hui, hx'.1, le_trans hx'.2.le (le_trans hbv (le_of_lt hb0))⟩
    have hpQ : (u, x) ∈ (originalTriangle ui).points := hpOff.1
    have hxK : (u, x) ∈ (closedTriangle ui b).points := by
      change ui ≤ u ∧ u ≤ x ∧ u ≤ b ∧ x ≤ b
      exact ⟨hui, hx'.1.le, huv.trans hbv, hx'.2.le.trans hbv⟩
    rcases hSource with ⟨_, hCentre, hSigns, _⟩
    have hLambdaPos := (hSigns (u, x) hpQ).1
    have hMuBounds := (hSigns (u, x) hpQ).2.2
    have hTBound := hT (u, x) hxK
    have hRadiusPos := hCentre.2.2.2.2 (u, x) hpOff
    have hTBound' : |scalarRatio F u x| ≤ CT * F.r u x := by simpa using hTBound
    have hSquare : (scalarRatio F u x) ^ 2 ≤ CT ^ 2 * (F.r u x) ^ 2 := by
      calc
        (scalarRatio F u x) ^ 2 = |scalarRatio F u x| ^ 2 := (sq_abs _).symm
        _ ≤ (CT * F.r u x) ^ 2 := (sq_le_sq).2 (by
          simpa only [abs_abs,
            abs_of_nonneg (mul_nonneg hCT (le_of_lt hRadiusPos))] using hTBound')
        _ = CT ^ 2 * (F.r u x) ^ 2 := by ring
    have hTheta : F.theta u x = F.lambda u x * scalarRatio F u x := by
      dsimp [scalarRatio]
      field_simp [ne_of_gt hLambdaPos]
    have hOneMinusNonneg : 0 ≤ 1 - mu F u x := by linarith [hMuBounds.2]
    have hOneMinusLe : 1 - mu F u x ≤ 1 := by linarith [hMuBounds.1]
    have hSquareScaled :
        (1 - mu F u x) * (scalarRatio F u x) ^ 2 ≤
          CT ^ 2 * (F.r u x) ^ 2 := by
      exact le_trans (by
        simpa using
          (mul_le_mul_of_nonneg_right hOneMinusLe
            (sq_nonneg (scalarRatio F u x)))) hSquare
    have hDifference :
        (1 - mu F u x) * (scalarRatio F u x) ^ 2 -
          CT ^ 2 * (F.r u x) ^ 2 ≤ 0 := sub_nonpos.mpr hSquareScaled
    have hDerivativeEquality :
        (1 - mu F u x) * (F.theta u x) ^ 2 / (2 * F.lambda u x) -
          (CT ^ 2 / 6) * (3 * (F.r u x) ^ 2 * F.lambda u x) =
        (F.lambda u x / 2) *
          ((1 - mu F u x) * (scalarRatio F u x) ^ 2 -
            CT ^ 2 * (F.r u x) ^ 2) := by
      rw [hTheta]
      field_simp [ne_of_gt hLambdaPos]
      ring
    have hDerivNonpos :
        (1 - mu F u x) * (F.theta u x) ^ 2 / (2 * F.lambda u x) -
          (CT ^ 2 / 6) * (3 * (F.r u x) ^ 2 * F.lambda u x) ≤ 0 := by
      rw [hDerivativeEquality]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hLambdaPos) (by norm_num))
        hDifference
    exact hDerivNonpos

theorem source_closedTriangle_mass_O_radius_cube
    {ui b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ b) (hb0 : b < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (closedTriangle ui b).points,
      0 ≤ F.m p.1 p.2 ∧ F.m p.1 p.2 ≤ C * (F.r p.1 p.2) ^ 3 := by
  have hSourceOriginal := hSource
  obtain ⟨CT, hCTPos, hT⟩ := source_closedTriangle_scalarRatio_O_radius hSource hui hb0
  let C : ℝ := CT ^ 2 / 6
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p hp
  change ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ b ∧ p.2 ≤ b at hp
  rcases hp with ⟨huiP, huv, hub, hvb⟩
  have hu0 : p.1 < 0 := lt_of_le_of_lt hub hb0
  have hMono := mass_outgoing_monotoneOn hSourceOriginal huiP hu0
  rcases hSource with ⟨_, hCentre, _, _⟩
  have hAxis : F.m p.1 p.1 = 0 ∧ F.r p.1 p.1 = 0 := by
    have hPoint : (p.1, p.1) ∈ (originalTriangle ui).points :=
      (originalTriangle_mem_iff ui (p.1, p.1)).mpr
        ⟨huiP, le_rfl, hu0, le_of_lt hu0⟩
    rcases hCentre.2.2.2.1 p.1 hPoint with ⟨hr, hm, _, _⟩
    exact ⟨hm, hr⟩
  have hmNonneg : 0 ≤ F.m p.1 p.2 := by
    have hMon := hMono ⟨le_rfl, le_of_lt hu0⟩
      ⟨huv, hvb.trans (le_of_lt hb0)⟩ huv
    simpa [hAxis.1] using hMon
  have hmUpper : F.m p.1 p.2 ≤ C * (F.r p.1 p.2) ^ 3 := by
    by_cases huvEq : p.1 = p.2
    · rw [← huvEq]
      simp [hAxis.1, hAxis.2]
    · have huvLt : p.1 < p.2 := lt_of_le_of_ne huv huvEq
      have hAntitone := mass_sub_radiusCube_antitoneOn_segment
        hSourceOriginal huiP huv hvb hb0 CT (le_of_lt hCTPos) hT
      have hCompared := hAntitone ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
      have hStart :
          (fun x => F.m p.1 x - (CT ^ 2 / 6) * (F.r p.1 x) ^ 3) p.1 = 0 := by
        simp [hAxis.1, hAxis.2]
      rw [hStart] at hCompared
      change F.m p.1 p.2 - C * (F.r p.1 p.2) ^ 3 ≤ 0 at hCompared
      linarith
  exact ⟨hmNonneg, hmUpper⟩

end ExtensionPrinciple.Proofs
