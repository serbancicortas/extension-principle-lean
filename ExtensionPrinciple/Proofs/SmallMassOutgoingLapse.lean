import ExtensionPrinciple.Proofs.SmallObservationInteriorMass
import ExtensionPrinciple.Proofs.CollarLapseDerivative
import ExtensionPrinciple.Proofs.GeometryBoundaryCalculus
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Source small-mass outgoing-rate weak-collar comparison, latest
TeX1241–1258. Uses the P12 mass envelope on the entire actual radial segment;
no lapse comparison is assumed and no frozen premise is changed. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_normalizedLapse_bound
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) < F.r p.1 p.2) :
    1-2*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/F.r p.1 p.2 ≤
      (-F.nu p.1 p.2)/(-F.nu p.1 (C.boundary p.1)) ∧
    (-F.nu p.1 p.2)/(-F.nu p.1 (C.boundary p.1)) ≤ 1 := by
  rcases p with ⟨u, v⟩
  have hpQ : (u, v) ∈ (originalTriangle ui).points := hp.1
  have hCoords := (originalTriangle_mem_iff ui (u, v)).mp hpQ
  have hui : ui ≤ u := hCoords.1
  have huv : u ≤ v := hCoords.2.1
  have hu0 : u < 0 := hCoords.2.2.1
  have hv0 : v ≤ 0 := hCoords.2.2.2
  have huC : u ∈ Set.Icc C.a0 C.a1 := hp.2.1
  let M : ℝ := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  have hStartMass := source_radiusCylinder_small_observation_interior_mass_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation _ hp
  have hMassUpper : F.m u v ≤ M := by simpa [M] using hStartMass.2
  have hMNonneg : 0 ≤ M := hStartMass.1.trans hMassUpper
  have hGapStart : 2 * M < F.r u v := by simpa [M] using hGap

  have huvStrict : u < v := by
    by_contra h
    have hvu : v ≤ u := le_of_not_gt h
    have huvEq : u = v := le_antisymm huv hvu
    subst v
    have hAxisRadius := (hSource.2.1.2.2.2.1 u hpQ).1
    rw [hAxisRadius] at hGapStart
    nlinarith only [hGapStart, hMNonneg]
  have hpOff : (u, v) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui, huvStrict, hv0⟩

  have hBoundary := hC.2.2 u huC
  have hBoundaryCoords :=
    (originalTriangle_offAxis_mem_iff ui (u, C.boundary u)).mp hBoundary.1
  have hBoundaryIcc : C.boundary u ∈ Set.Icc u 0 :=
    ⟨le_of_lt hBoundaryCoords.2.1, hBoundaryCoords.2.2⟩
  have hLabels := radiusCylinder_point_label_bounds hSource hC hp
  have hvBoundary : v ≤ C.boundary u := hLabels.2.1
  let J : Set ℝ := Set.Icc v (C.boundary u)
  have hSegmentSubset : J ⊆ Set.Icc u 0 := by
    intro x hx
    exact ⟨huv.trans hx.1, hx.2.trans hBoundaryIcc.2⟩
  have hRadiusMono := radius_outgoing_strictMonoOn hSource hui hu0
  have hSegmentFacts : ∀ x ∈ J,
      (u, x) ∈ (originalTriangle ui).offAxis ∧
      (u, x) ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
      2 * M < F.r u x := by
    intro x hx
    have hUx : u < x := lt_of_lt_of_le huvStrict hx.1
    have hx0 : x ≤ 0 := hx.2.trans hBoundaryIcc.2
    have hpX : (u, x) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, x)).mpr ⟨hui, hUx, hx0⟩
    have hxIcc : x ∈ Set.Icc u 0 := ⟨hUx.le, hx0⟩
    have hRadiusLower := hRadiusMono.monotoneOn
      ⟨huv, hv0⟩ hxIcc hx.1
    have hRadiusUpper := hRadiusMono.monotoneOn hxIcc hBoundaryIcc hx.2
    rw [hBoundary.2] at hRadiusUpper
    have hpXPoints : (u, x) ∈ (originalTriangle ui).points := hpX.1
    have hpXCylinder : (u, x) ∈ Internal.cylinderPoints
        (originalTriangle ui) F C := ⟨hpXPoints, huC, hRadiusUpper⟩
    refine ⟨hpX, hpXCylinder, ?_⟩
    exact hGapStart.trans_le hRadiusLower

  let g : ℝ → ℝ := fun x =>
    (-F.nu u x) * F.r u x / (F.r u x - 2 * M)
  have hNuContinuous0 : ContinuousOn (F.nu u) (Set.Icc u 0) := by
    have hSlice := (C1On_vSlice hSource.1.2.1 u).continuousOn
    simpa only [originalTriangle_vSlice_eq_Icc ui u hui hu0] using hSlice
  have hRadiusContinuous0 := source_radius_continuousOn_vSegment hSource hui hu0
  have hNuContinuous : ContinuousOn (F.nu u) J := hNuContinuous0.mono hSegmentSubset
  have hRadiusContinuous : ContinuousOn (F.r u) J := hRadiusContinuous0.mono hSegmentSubset
  have hDenContinuous : ContinuousOn (fun x => F.r u x - 2 * M) J :=
    hRadiusContinuous.sub continuousOn_const
  have hGContinuous : ContinuousOn g J := by
    dsimp [g]
    refine (hNuContinuous.neg.mul hRadiusContinuous).div hDenContinuous ?_
    intro x hx
    exact ne_of_gt (sub_pos.mpr (hSegmentFacts x hx).2.2)

  have hSlopeNonpos : ∀ x ∈ Set.Ioo v (C.boundary u),
      (-F.nu u x) * F.lambda u x * (mu F u x * F.r u x - 2 * M) /
        ((1 - mu F u x) * (F.r u x - 2 * M) ^ 2) ≤ 0 := by
    intro x hx
    have hxJ : x ∈ J := ⟨hx.1.le, hx.2.le⟩
    obtain ⟨hpX, hpXCylinder, hGapX⟩ := hSegmentFacts x hxJ
    have hPoints := hpX.1
    have hSigns := hSource.2.2.1 (u, x) hPoints
    have hRpos := hSource.2.1.2.2.2.2 (u, x) hpX
    have hRhoPos : 0 < -F.nu u x := neg_pos.mpr hSigns.2.1
    have hMarginPos : 0 < 1 - mu F u x := sub_pos.mpr hSigns.2.2.2
    have hGapPos : 0 < F.r u x - 2 * M := sub_pos.mpr hGapX
    have hMassX := source_radiusCylinder_small_observation_interior_mass_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation _ hpXCylinder
    have hMassXUpper : F.m u x ≤ M := by simpa [M] using hMassX.2
    have hMuMass := mu_eq_mass_ratio_on hSource hpX.1
    have hMuRadius : mu F u x * F.r u x = 2 * F.m u x := by
      calc
        mu F u x * F.r u x = (2 * F.m u x / F.r u x) * F.r u x :=
          congrArg (fun y : ℝ => y * F.r u x) hMuMass
        _ = 2 * F.m u x := by field_simp [ne_of_gt hRpos]
    have hCoefficient : mu F u x * F.r u x - 2 * M ≤ 0 := by
      rw [hMuRadius]
      nlinarith only [hMassXUpper]
    have hNumerator :
        (-F.nu u x) * F.lambda u x * (mu F u x * F.r u x - 2 * M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hRhoPos.le hSigns.1.le) hCoefficient
    have hDenominator : 0 <
        (1 - mu F u x) * (F.r u x - 2 * M) ^ 2 :=
      mul_pos hMarginPos (sq_pos_of_pos hGapPos)
    exact div_nonpos_of_nonpos_of_nonneg hNumerator hDenominator.le

  have hGDerivative : ∀ x ∈ Set.Ioo v (C.boundary u),
      HasDerivWithinAt g
        ((-F.nu u x) * F.lambda u x * (mu F u x * F.r u x - 2 * M) /
          ((1 - mu F u x) * (F.r u x - 2 * M) ^ 2))
        (interior J) x := by
    intro x hx
    have hxJ : x ∈ J := ⟨hx.1.le, hx.2.le⟩
    obtain ⟨hpX, _, hGapX⟩ := hSegmentFacts x hxJ
    have hWeight := source_collarLapse_weight_hasDerivWithinAt hSource hpX hGapX
    have hSlice := originalTriangle_vSlice_eq_Icc ui u hui hu0
    rw [hSlice] at hWeight
    have hInteriorSubset : interior J ⊆ Set.Icc u 0 := by
      intro y hy
      have hyJ := interior_subset hy
      exact ⟨huv.trans hyJ.1, hyJ.2.trans hBoundaryIcc.2⟩
    have hRestrict := hWeight.mono hInteriorSubset
    simpa only [g] using hRestrict

  have hAntitone : AntitoneOn g J := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (D := J) (f := g)
      (f' := fun x =>
        (-F.nu u x) * F.lambda u x * (mu F u x * F.r u x - 2 * M) /
          ((1 - mu F u x) * (F.r u x - 2 * M) ^ 2))
      (convex_Icc v (C.boundary u)) hGContinuous ?_ ?_
    · intro x hx
      have hx' : x ∈ Set.Ioo v (C.boundary u) := by simpa [J, interior_Icc] using hx
      exact hGDerivative x hx'
    · intro x hx
      have hx' : x ∈ Set.Ioo v (C.boundary u) := by simpa [J, interior_Icc] using hx
      exact hSlopeNonpos x hx'

  have hBoundaryRho : 0 < -F.nu u (C.boundary u) :=
    neg_pos.mpr ((hSource.2.2.1 (u, C.boundary u) hBoundary.1.1).2.1)
  have hBoundaryGap : 0 < C.radius - 2 * M := by
    rw [← hBoundary.2]
    exact sub_pos.mpr ((hSegmentFacts (C.boundary u) ⟨hvBoundary, le_rfl⟩).2.2)
  have hBoundaryWeightLower : -F.nu u (C.boundary u) ≤ g (C.boundary u) := by
    change -F.nu u (C.boundary u) ≤
      (-F.nu u (C.boundary u)) * F.r u (C.boundary u) /
        (F.r u (C.boundary u) - 2 * M)
    rw [hBoundary.2]
    apply (le_div_iff₀ hBoundaryGap).2
    have hDropNonneg : 0 ≤ (-F.nu u (C.boundary u)) * (2 * M) :=
      mul_nonneg hBoundaryRho.le (mul_nonneg (by norm_num) hMNonneg)
    rw [mul_sub]
    exact sub_le_self _ hDropNonneg
  have hWeightCompare : -F.nu u (C.boundary u) ≤ g v := by
    exact hBoundaryWeightLower.trans
      (hAntitone ⟨le_rfl, hvBoundary⟩ ⟨hvBoundary, le_rfl⟩ hvBoundary)
  have hRposStart : 0 < F.r u v := hSource.2.1.2.2.2.2 (u, v) hpOff
  have hRhoPosStart : 0 < -F.nu u v := neg_pos.mpr (hSource.2.2.1 (u, v) hpQ).2.1
  have hBoundaryGapStart : 0 < F.r u v - 2 * M := sub_pos.mpr hGapStart
  have hCross : (-F.nu u (C.boundary u)) * (F.r u v - 2 * M) ≤
      (-F.nu u v) * F.r u v := by
    apply (le_div_iff₀ hBoundaryGapStart).mp
    simpa [g] using hWeightCompare
  have hLower : 1 - 2 * M / F.r u v ≤
      (-F.nu u v) / (-F.nu u (C.boundary u)) := by
    calc
      1 - 2 * M / F.r u v = (F.r u v - 2 * M) / F.r u v := by
        field_simp [ne_of_gt hRposStart]
      _ ≤ (-F.nu u v) / (-F.nu u (C.boundary u)) :=
        (div_le_div_iff₀ hRposStart hBoundaryRho).2 (by simpa [mul_comm] using hCross)

  have hNuAntitone := source_nu_outgoing_antitoneOn hSource hui hu0
  have hNuOrder := hNuAntitone ⟨huv, hv0⟩ hBoundaryIcc hvBoundary
  have hRhoOrder : -F.nu u v ≤ -F.nu u (C.boundary u) := by linarith
  have hUpper : (-F.nu u v) / (-F.nu u (C.boundary u)) ≤ 1 := by
    rw [div_le_iff₀ hBoundaryRho]
    simpa using hRhoOrder
  simpa [M] using And.intro hLower hUpper

end ExtensionPrinciple.Proofs
