import ExtensionPrinciple.Proofs.CollarLogLapseIntegral
import ExtensionPrinciple.Proofs.CollarAnnularLogComparison
import ExtensionPrinciple.Proofs.CollarInteriorMassBounds

/-! Final normalized-lapse/margin comparison, latest TeX 989–997. The collar
mass cap and all endpoint signs are derived from the actual source cylinder;
the only local hypothesis is the paper's annular gap at the chosen point. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On a collar point beyond twice the produced mass cap, the normalized
lapse comparison controls the inverse lapse-margin ratio by the boundary
margin divided by the local geometric margin. -/
theorem source_radiusCylinder_inverseLapse_margin_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2 * (Internal.boundaryTrace C F.m C.a0 +
        radiusCylinderIncomingFluxTotal F C) < F.r p.1 p.2) :
    (1 - mu F p.1 p.2) /
        ((-F.nu p.1 p.2) / (-F.nu p.1 (C.boundary p.1))) ≤
      (1 - mu F p.1 (C.boundary p.1)) /
        (1 - 2 * (Internal.boundaryTrace C F.m C.a0 +
          radiusCylinderIncomingFluxTotal F C) / F.r p.1 p.2) := by
  rcases p with ⟨u,v⟩
  have hpQ : (u,v) ∈ (originalTriangle ui).points := hp.1
  have hCoords := (originalTriangle_mem_iff ui (u,v)).mp hpQ
  have hui : ui ≤ u := hCoords.1
  have huv : u ≤ v := hCoords.2.1
  have hv0 : v ≤ 0 := hCoords.2.2.2
  have huC : u ∈ Set.Icc C.a0 C.a1 := hp.2.1
  let M : ℝ := Internal.boundaryTrace C F.m C.a0 +
    radiusCylinderIncomingFluxTotal F C
  have hStartMass := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hMNonneg : 0 ≤ M := by simpa [M] using hStartMass.1.trans hStartMass.2
  have hGapStart : 2 * M < F.r u v := by simpa [M] using hGap
  have hGapPoint : 2 * F.m u v < F.r u v :=
    (mul_le_mul_of_nonneg_left hStartMass.2 (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hGapStart
  have hRpos : 0 < F.r u v := by nlinarith only [hMNonneg,hGapStart]
  have huvStrict : u < v := by
    by_contra h
    have hvu : v ≤ u := le_of_not_gt h
    have huvEq : u = v := le_antisymm huv hvu
    subst v
    have hAxisRadius := (hSource.2.1.2.2.2.1 u hpQ).1
    rw [hAxisRadius] at hGapStart
    nlinarith only [hGapStart,hMNonneg]
  have hpOff : (u,v) ∈ (originalTriangle ui).offAxis :=
    (originalTriangle_offAxis_mem_iff ui (u,v)).mpr ⟨hui,huvStrict,hv0⟩
  have hBoundary := hC.2.2 u huC
  have hLabels := radiusCylinder_point_label_bounds hSource hC hp
  have hvBoundary : v ≤ C.boundary u := hLabels.2.1
  have hBoundaryCylinder : (u,C.boundary u) ∈
      Internal.cylinderPoints (originalTriangle ui) F C := by
    refine ⟨hBoundary.1.1,huC,?_⟩
    rw [hBoundary.2]
  have hBoundaryMass := source_radiusCylinder_interiorMass_collar_bound
    hSource hC hBoundaryCylinder
  have hGapBoundary : 2 * F.m u (C.boundary u) < F.r u v := by
    have hMassCap : F.m u (C.boundary u) ≤ M := by simpa [M] using hBoundaryMass.2
    exact (mul_le_mul_of_nonneg_left hMassCap (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hGapStart

  have hBoundaryNu : F.nu u (C.boundary u) < 0 :=
    (hSource.2.2.1 (u,C.boundary u) hBoundary.1.1).2.1
  have hPointSigns := hSource.2.2.1 (u,v) hpQ
  have hPointNu : F.nu u v < 0 := hPointSigns.2.1
  have hPointMargin : 0 < 1 - mu F u v := sub_pos.mpr hPointSigns.2.2.2
  have hBoundaryMargin : 0 < 1 - mu F u (C.boundary u) :=
    sub_pos.mpr ((hSource.2.2.1 (u,C.boundary u) hBoundary.1.1).2.2.2)
  have hRhoPos : 0 < (-F.nu u v) / (-F.nu u (C.boundary u)) :=
    div_pos (neg_pos.mpr hPointNu) (neg_pos.mpr hBoundaryNu)
  let rho : ℝ := (-F.nu u v) / (-F.nu u (C.boundary u))
  have hRhoPos' : 0 < rho := by simpa [rho] using hRhoPos
  have hNuRatio : F.nu u v / F.nu u (C.boundary u) = rho := by
    dsimp [rho]
    field_simp [ne_of_lt hPointNu,ne_of_lt hBoundaryNu]

  have hLogIntegral := source_normalizedNuMargin_log_integral hSource hpOff
    hBoundary.1 hvBoundary hBoundary.1.1
  rw [div_self (ne_of_lt hBoundaryNu), hNuRatio] at hLogIntegral
  have hLogIdentity :
      Real.log ((1 - mu F u v) / rho) -
        Real.log (1 - mu F u (C.boundary u)) =
        ∫ x in v..C.boundary u,
          F.lambda u x * (scalarRatio F u x)^2 / F.r u x := by
    have hlog := hLogIntegral
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (ne_of_gt hBoundaryMargin),
      Real.log_div (ne_of_gt hRhoPos') (ne_of_gt hPointMargin)] at hlog
    simp only [Real.log_one] at hlog
    rw [Real.log_div (ne_of_gt hPointMargin) (ne_of_gt hRhoPos')]
    linarith only [hlog]

  have hAnnular := source_radiusCylinder_annular_log_integral_bound hSource hC hp hGap
  have hAnnularDen : 0 < F.r u v - 2 * F.m u (C.boundary u) :=
    sub_pos.mpr hGapBoundary
  have hExpIntegral :
      Real.exp (∫ x in v..C.boundary u,
        F.lambda u x * (scalarRatio F u x)^2 / F.r u x) ≤
      (F.r u v - 2 * F.m u v) /
        (F.r u v - 2 * F.m u (C.boundary u)) := by
    have h := Real.exp_le_exp.mpr hAnnular
    rw [Real.exp_log (div_pos (sub_pos.mpr hGapPoint) hAnnularDen)] at h
    exact h
  have hMarginIdentity :
      (1 - mu F u v) / rho =
        (1 - mu F u (C.boundary u)) *
          Real.exp (∫ x in v..C.boundary u,
            F.lambda u x * (scalarRatio F u x)^2 / F.r u x) := by
    have hExp := congrArg Real.exp hLogIdentity
    rw [Real.exp_sub, Real.exp_log (div_pos hPointMargin hRhoPos'),
      Real.exp_log hBoundaryMargin] at hExp
    calc
      (1 - mu F u v) / rho =
          ((1 - mu F u v) / rho / (1 - mu F u (C.boundary u))) *
            (1 - mu F u (C.boundary u)) := by
              field_simp [ne_of_gt hBoundaryMargin]
      _ = Real.exp (∫ x in v..C.boundary u,
            F.lambda u x * (scalarRatio F u x)^2 / F.r u x) *
            (1 - mu F u (C.boundary u)) := congrArg
              (fun y : ℝ => y * (1 - mu F u (C.boundary u))) hExp
      _ = (1 - mu F u (C.boundary u)) *
            Real.exp (∫ x in v..C.boundary u,
              F.lambda u x * (scalarRatio F u x)^2 / F.r u x) := by ring

  have hRminusMassNonneg : 0 ≤ F.r u v - 2 * F.m u v :=
    (sub_pos.mpr hGapPoint).le
  have hRminusMassLE : F.r u v - 2 * F.m u v ≤ F.r u v := by
    nlinarith only [hStartMass.1]
  have hRminusMCap : F.r u v - 2 * M ≤ F.r u v - 2 * F.m u (C.boundary u) := by
    have hMassCap : F.m u (C.boundary u) ≤ M := by simpa [M] using hBoundaryMass.2
    nlinarith only [hMassCap]
  have hDenM : 0 < F.r u v - 2 * M := sub_pos.mpr hGapStart
  have hRatioCap :
      (F.r u v - 2 * F.m u v) /
          (F.r u v - 2 * F.m u (C.boundary u)) ≤
        F.r u v / (F.r u v - 2 * M) := by
    calc
      (F.r u v - 2 * F.m u v) /
          (F.r u v - 2 * F.m u (C.boundary u)) ≤
        (F.r u v - 2 * F.m u v) / (F.r u v - 2 * M) :=
          div_le_div_of_nonneg_left hRminusMassNonneg hDenM hRminusMCap
      _ ≤ F.r u v / (F.r u v - 2 * M) :=
        div_le_div_of_nonneg_right hRminusMassLE hDenM.le
  have hGeometricMargin :
      F.r u v / (F.r u v - 2 * M) = 1 / (1 - 2 * M / F.r u v) := by
    field_simp [ne_of_gt hRpos,ne_of_gt (sub_pos.mpr hGapStart)]
  have hFinal :
      (1 - mu F u v) / rho ≤
        (1 - mu F u (C.boundary u)) / (1 - 2 * M / F.r u v) := by
    calc
      (1 - mu F u v) / rho =
          (1 - mu F u (C.boundary u)) *
            Real.exp (∫ x in v..C.boundary u,
              F.lambda u x * (scalarRatio F u x)^2 / F.r u x) := hMarginIdentity
      _ ≤ (1 - mu F u (C.boundary u)) *
          ((F.r u v - 2 * F.m u v) /
            (F.r u v - 2 * F.m u (C.boundary u))) :=
          mul_le_mul_of_nonneg_left hExpIntegral hBoundaryMargin.le
      _ ≤ (1 - mu F u (C.boundary u)) *
          (F.r u v / (F.r u v - 2 * M)) :=
          mul_le_mul_of_nonneg_left hRatioCap hBoundaryMargin.le
      _ = (1 - mu F u (C.boundary u)) /
          (1 - 2 * M / F.r u v) := by rw [hGeometricMargin]; ring
  simpa [rho,M] using hFinal

end ExtensionPrinciple.Proofs
