import ExtensionPrinciple.Proofs.CollarMassLogIntegral
import ExtensionPrinciple.Proofs.CollarInteriorMassBounds
import ExtensionPrinciple.Proofs.GeometryBoundaryCalculus
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Annular comparison of the scalar energy with the mass logarithm,
latest TeX 989–997. The local gap is the collar condition at the inner point;
the mass cap and positivity on the whole outgoing segment are proved from
source and cylinder data. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The scalar energy on an actual collar ray is bounded by the logarithmic
mass comparison at the inner radius. -/
theorem source_radiusCylinder_annular_log_integral_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2 * (Internal.boundaryTrace C F.m C.a0 +
        radiusCylinderIncomingFluxTotal F C) < F.r p.1 p.2) :
    ∫ x in p.2..C.boundary p.1,
      F.lambda p.1 x * (scalarRatio F p.1 x)^2 / F.r p.1 x ≤
      Real.log ((F.r p.1 p.2 - 2 * F.m p.1 p.2) /
        (F.r p.1 p.2 - 2 * F.m p.1 (C.boundary p.1))) := by
  rcases p with ⟨u,v⟩
  have hpQ : (u,v) ∈ (originalTriangle ui).points := hp.1
  have hCoords := (originalTriangle_mem_iff ui (u,v)).mp hpQ
  have hui : ui ≤ u := hCoords.1
  have huv : u ≤ v := hCoords.2.1
  have hu0 : u < 0 := hCoords.2.2.1
  have hv0 : v ≤ 0 := hCoords.2.2.2
  have huC : u ∈ Set.Icc C.a0 C.a1 := hp.2.1
  let M : ℝ := Internal.boundaryTrace C F.m C.a0 +
    radiusCylinderIncomingFluxTotal F C
  have hStartMass := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hMNonneg : 0 ≤ M := by simpa [M] using hStartMass.1.trans hStartMass.2
  have hGapStart : 2 * M < F.r u v := by simpa [M] using hGap
  have hGapStartMass : 2 * F.m u v < F.r u v :=
    (mul_le_mul_of_nonneg_left hStartMass.2 (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hGapStart
  have huvStrict : u < v := by
    by_contra h
    have hvu : v ≤ u := le_of_not_gt h
    have huvEq : u = v := le_antisymm huv hvu
    subst v
    have hAxisRadius := (hSource.2.1.2.2.2.1 u hpQ).1
    rw [hAxisRadius] at hGapStart
    nlinarith only [hGapStart, hMNonneg]
  have hpOff : (u,v) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u,v)).mpr ⟨hui,huvStrict,hv0⟩

  have hBoundary := hC.2.2 u huC
  have hBoundaryCoords :=
    (originalTriangle_offAxis_mem_iff ui (u,C.boundary u)).mp hBoundary.1
  have hBoundaryIcc : C.boundary u ∈ Set.Icc u 0 :=
    ⟨le_of_lt hBoundaryCoords.2.1,hBoundaryCoords.2.2⟩
  have hLabels := radiusCylinder_point_label_bounds hSource hC hp
  have hvBoundary : v ≤ C.boundary u := hLabels.2.1
  have hBoundaryCylinder : (u,C.boundary u) ∈
      Internal.cylinderPoints (originalTriangle ui) F C := by
    refine ⟨hBoundary.1.1,huC,?_⟩
    rw [hBoundary.2]
  have hBoundaryMass := source_radiusCylinder_interiorMass_collar_bound
    hSource hC hBoundaryCylinder
  have hGapBoundary : 2 * F.m u (C.boundary u) < F.r u v := by
    have hMassCap : F.m u (C.boundary u) ≤ M := by
      simpa [M] using hBoundaryMass.2
    exact (mul_le_mul_of_nonneg_left hMassCap (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hGapStart

  let I : Set ℝ := Set.Icc v (C.boundary u)
  have hSegmentSubset : I ⊆ Set.Icc u 0 := by
    intro x hx
    exact ⟨huv.trans hx.1,hx.2.trans hBoundaryIcc.2⟩
  have hRadiusMono := radius_outgoing_strictMonoOn hSource hui hu0
  have hSegmentFacts : ∀ x ∈ I,
      (u,x) ∈ (originalTriangle ui).offAxis ∧
      (u,x) ∈ Internal.cylinderPoints (originalTriangle ui) F C ∧
      F.r u v ≤ F.r u x ∧ 2 * F.m u x < F.r u v := by
    intro x hx
    have huX : u < x := lt_of_lt_of_le huvStrict hx.1
    have hx0 : x ≤ 0 := hx.2.trans hBoundaryIcc.2
    have hpX : (u,x) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u,x)).mpr ⟨hui,huX,hx0⟩
    have hxIcc : x ∈ Set.Icc u 0 := ⟨huX.le,hx0⟩
    have hRadiusLower := hRadiusMono.monotoneOn ⟨huv,hv0⟩ hxIcc hx.1
    have hRadiusUpper := hRadiusMono.monotoneOn hxIcc hBoundaryIcc hx.2
    rw [hBoundary.2] at hRadiusUpper
    have hpXCylinder : (u,x) ∈ Internal.cylinderPoints (originalTriangle ui) F C :=
      ⟨hpX.1,huC,hRadiusUpper⟩
    have hMassX := source_radiusCylinder_interiorMass_collar_bound hSource hC hpXCylinder
    have hMassCap : F.m u x ≤ M := by simpa [M] using hMassX.2
    have hGapX : 2 * F.m u x < F.r u v :=
      (mul_le_mul_of_nonneg_left hMassCap (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hGapStart
    exact ⟨hpX,hpXCylinder,hRadiusLower,hGapX⟩

  have hSlice : I ⊆ (originalTriangle ui).vSlice u := by
    rw [originalTriangle_vSlice_eq_Icc ui u hui hu0]
    exact hSegmentSubset
  have hThetaContinuous : ContinuousOn (F.theta u) I :=
    ((C1On_vSlice hSource.1.2.2.2.1 u).continuousOn).mono hSlice
  have hLambdaContinuous : ContinuousOn (F.lambda u) I :=
    ((C1On_vSlice hSource.1.1 u).continuousOn).mono hSlice
  have hRadiusContinuous :=
    (source_radius_continuousOn_vSegment hSource hui hu0).mono hSegmentSubset
  have hScalarContinuous : ContinuousOn (scalarRatio F u) I := by
    have h := hThetaContinuous.div hLambdaContinuous (fun x hx =>
      ne_of_gt ((hSource.2.2.1 (u,x) (hSegmentFacts x hx).1.1).1))
    exact h.congr (fun x hx => rfl)
  have hTargetContinuous : ContinuousOn
      (fun x => F.lambda u x * (scalarRatio F u x)^2 / F.r u x) I :=
    (hLambdaContinuous.mul (hScalarContinuous.pow 2)).div hRadiusContinuous
      (fun x hx => ne_of_gt (hSource.2.1.2.2.2.2 (u,x) (hSegmentFacts x hx).1))
  have hMassContinuous : ContinuousOn (F.m u) I :=
    (source_mass_continuousOn_vSegment hSource hui hu0).mono hSegmentSubset
  have hDenContinuous : ContinuousOn (fun x => F.r u v - 2 * F.m u x) I :=
    (continuousOn_const (c := F.r u v)).sub
      ((continuousOn_const (c := (2 : ℝ))).mul hMassContinuous)
  have hLogDensityContinuous : ContinuousOn
      (fun x => (1 - mu F u x) * (F.theta u x)^2 /
        (F.lambda u x * (F.r u v - 2 * F.m u x))) I := by
    have hMuContinuous : ContinuousOn (fun x => mu F u x) I :=
      hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => (hSegmentFacts x hx).1.1)
    refine (((continuousOn_const (c := (1 : ℝ))).sub hMuContinuous).mul
      (hThetaContinuous.pow 2)).div (hLambdaContinuous.mul hDenContinuous) ?_
    intro x hx
    exact ne_of_gt (mul_pos
      ((hSource.2.2.1 (u,x) (hSegmentFacts x hx).1.1).1)
      (sub_pos.mpr (hSegmentFacts x hx).2.2.2))
  have hDensityCompare : ∀ x ∈ I,
      F.lambda u x * (scalarRatio F u x)^2 / F.r u x ≤
        (1 - mu F u x) * (F.theta u x)^2 /
          (F.lambda u x * (F.r u v - 2 * F.m u x)) := by
    intro x hx
    obtain ⟨hpX,⟨_,⟨hRadiusLower,hGapX⟩⟩⟩ := hSegmentFacts x hx
    have hSigns := hSource.2.2.1 (u,x) hpX.1
    have hRpos := hSource.2.1.2.2.2.2 (u,x) hpX
    have hMuRatio := mu_eq_mass_ratio_on hSource hpX.1
    have hMuIdentity : 1 - mu F u x = (F.r u x - 2 * F.m u x) / F.r u x := by
      rw [hMuRatio]
      field_simp [ne_of_gt hRpos]
    have hThetaIdentity : F.theta u x = F.lambda u x * scalarRatio F u x := by
      simp [scalarRatio]
      field_simp [ne_of_gt hSigns.1]
    have hDenRadius : 0 < F.r u v - 2 * F.m u x := sub_pos.mpr hGapX
    have hFactor : 1 ≤ (F.r u x - 2 * F.m u x) /
        (F.r u v - 2 * F.m u x) :=
      (le_div_iff₀ hDenRadius).2 (by nlinarith only [hRadiusLower])
    have hIdentity :
        (1 - mu F u x) * (F.theta u x)^2 /
            (F.lambda u x * (F.r u v - 2 * F.m u x)) =
          (F.lambda u x * (scalarRatio F u x)^2 / F.r u x) *
            ((F.r u x - 2 * F.m u x) /
              (F.r u v - 2 * F.m u x)) := by
      rw [hMuIdentity,hThetaIdentity]
      field_simp [ne_of_gt hRpos,ne_of_gt hSigns.1,ne_of_gt hDenRadius]
    rw [hIdentity]
    exact le_mul_of_one_le_right
      (div_nonneg (mul_nonneg hSigns.1.le (sq_nonneg (scalarRatio F u x))) hRpos.le)
      hFactor

  have hMassLog := source_collarMass_log_integral hSource hpOff
    hBoundary.1 hvBoundary hGapBoundary
  have hIntegralComparison := intervalIntegral.integral_mono_on
    (μ := volume) hvBoundary
    (hTargetContinuous.intervalIntegrable_of_Icc hvBoundary)
    (hLogDensityContinuous.intervalIntegrable_of_Icc hvBoundary)
    hDensityCompare
  have hLogQuotient :
      Real.log (F.r u v - 2 * F.m u v) -
          Real.log (F.r u v - 2 * F.m u (C.boundary u)) =
        Real.log ((F.r u v - 2 * F.m u v) /
          (F.r u v - 2 * F.m u (C.boundary u))) := by
    rw [← Real.log_div (ne_of_gt (sub_pos.mpr hGapStartMass))
      (ne_of_gt (sub_pos.mpr hGapBoundary))]
  rw [← hMassLog, hLogQuotient] at hIntegralComparison
  exact hIntegralComparison

end ExtensionPrinciple.Proofs
