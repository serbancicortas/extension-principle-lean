import ExtensionPrinciple.Proofs.SmallMassOuterMassIncrement
import ExtensionPrinciple.Proofs.SmallMassLateBoundaryMass
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import Mathlib.Tactic

/-! Coarse outer-annulus mass localization, latest TeX 1419–1450. The
κ,K-dependent coefficient is fixed before the source, scale, or slice data. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A coefficient that simultaneously absorbs the source annulus increment
and late outer-mass lower-bound errors. It depends only on κ and K. -/
def smallMassOuterLocalizationConstant (κ K : ℝ) : ℝ :=
  5 + K + 649*(smallMassAnnulusChargeConstant κ K)^2 +
    8*K^2 + (smallMassThetaDecompositionConstant K)^2

theorem smallMassOuterLocalizationConstant_pos {κ K : ℝ} (hK : 1 ≤ K) :
    0 < smallMassOuterLocalizationConstant κ K := by
  unfold smallMassOuterLocalizationConstant
  positivity

/-- On a late slice, the source-controlled mass increment from the current
row at radius `ell*M` to the outer boundary is small, while the outer mass
has its source-derived lower bound. -/
theorem source_radiusCylinder_small_observation_outer_localization
    {ui κ K δ s ell : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : (K+2)*C.radius ≤ s)
    (hEll : 64 ≤ ell)
    (hEllRadius : ell*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let Q := smallMassAnnulusChargeConstant κ K
    let Cθ := smallMassThetaDecompositionConstant K
    let CκK := smallMassOuterLocalizationConstant κ K
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv (ell*M)) ≤
        CκK*(M/ell+E) ∧
      κ*(Internal.boundaryTrace C F.m C.a0-CκK*(E+M^2/C.radius)) ≤
        radiusCylinderChartMass F C s s := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Q := smallMassAnnulusChargeConstant κ K
  let Cθ := smallMassThetaDecompositionConstant K
  let CκK := smallMassOuterLocalizationConstant κ K
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let b := ell*M
  change radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv b) ≤
      CκK*(M/ell+E) ∧
    κ*(Internal.boundaryTrace C F.m C.a0-CκK*(E+M^2/C.radius)) ≤
      radiusCylinderChartMass F C s s

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hEllPos : 0 < ell := lt_of_lt_of_le (by norm_num) hEll
  have hRadius : 0 < C.radius := hC.2.1
  have hBPos : 0 < b := mul_pos hEllPos hM
  have hBLower : 32*M ≤ b := by
    dsimp [b]
    have h32 : (32:ℝ) ≤ ell := by linarith
    exact mul_le_mul_of_nonneg_right h32 hM.le
  have hOuterSize : 64*M ≤ C.radius := by
    dsimp [M] at hEllRadius ⊢
    calc
      64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤
          ell*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) := by
        exact mul_le_mul_of_nonneg_right hEll (by positivity)
      _ ≤ C.radius := hEllRadius
  have hBUpper : b ≤ C.radius := by
    dsimp [b,M]
    exact hEllRadius

  have hWholeTimePos : 0 < radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_chart_boundary_normalization hSource hC).2.1
  have hWholeObservation := radiusCylinder_boundaryObservation_chart hSource hC c
  let H := radiusCylinderChartObservationDensity F C c
  have hWhole :
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1, H s) = E := by
    simpa only [H,E] using hWholeObservation
  have hENonneg : 0 ≤ E := by
    rw [← hWhole]
    apply intervalIntegral.integral_nonneg hWholeTimePos.le
    intro x hx
    change 0 ≤ _^2+_^2
    positivity

  have hQSq : 0 ≤ Q^2 := sq_nonneg Q
  have hThetaSq : 0 ≤ Cθ^2 := sq_nonneg Cθ
  have hKNonneg : 0 ≤ K := le_trans (by norm_num) hK
  have hLocalizationChargeCoeff : 648*Q^2 ≤ CκK := by
    change 648*Q^2 ≤ 5+K+649*Q^2+8*K^2+Cθ^2
    nlinarith [hQSq,hThetaSq,hKNonneg]
  have hLocalizationEnergyCoeff : 4+8*K^2+Cθ^2 ≤ CκK := by
    change 4+8*K^2+Cθ^2 ≤ 5+K+649*Q^2+8*K^2+Cθ^2
    nlinarith [hQSq,hThetaSq,hKNonneg]
  have hLocalizationMassCoeff : 1+K ≤ CκK := by
    change 1+K ≤ 5+K+649*Q^2+8*K^2+Cθ^2
    nlinarith [hQSq,hThetaSq,hKNonneg]
  have hLocalizationQCoeff : Q^2 ≤ CκK := by
    change Q^2 ≤ 5+K+649*Q^2+8*K^2+Cθ^2
    nlinarith [hQSq,hThetaSq,hKNonneg]

  have hEllSq : 1 ≤ ell^2 := by
    nlinarith [sq_nonneg (ell-1)]
  have hInvEllSq : 1/ell^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hEllPos)).2
    nlinarith [hEllSq]
  have hScaleProfile :
      648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2 =
        648*Q^2*(M/ell)+(4+8*K^2)*E+Cθ^2*E/ell^2 := by
    dsimp [b]
    field_simp [ne_of_gt hM,ne_of_gt hEllPos]
    <;> ring
  have hNoiseScale : Cθ^2*E/ell^2 ≤ Cθ^2*E := by
    apply (div_le_iff₀ (sq_pos_of_pos hEllPos)).2
    have hNoiseNonneg : 0 ≤ Cθ^2*E := mul_nonneg hThetaSq hENonneg
    nlinarith [mul_nonneg hNoiseNonneg (sub_nonneg.mpr hEllSq)]
  have hProfileBound :
      648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2 ≤
        CκK*(M/ell+E) := by
    rw [hScaleProfile]
    have hScaled' :
        648*Q^2*(M/ell)+(4+8*K^2)*E+Cθ^2*E/ell^2 ≤
          648*Q^2*(M/ell)+(4+8*K^2+Cθ^2)*E := by
      calc
        648*Q^2*(M/ell)+(4+8*K^2)*E+Cθ^2*E/ell^2 ≤
            648*Q^2*(M/ell)+(4+8*K^2)*E+Cθ^2*E := by
          exact add_le_add le_rfl hNoiseScale
        _ = 648*Q^2*(M/ell)+(4+8*K^2+Cθ^2)*E := by ring
    calc
      648*Q^2*(M/ell)+(4+8*K^2)*E+Cθ^2*E/ell^2 ≤
          648*Q^2*(M/ell)+(4+8*K^2+Cθ^2)*E := hScaled'
      _ ≤ CκK*(M/ell)+CκK*E := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hLocalizationChargeCoeff
            (div_nonneg hM.le hEllPos.le)
        · exact mul_le_mul_of_nonneg_right hLocalizationEnergyCoeff hENonneg
      _ = CκK*(M/ell+E) := by ring

  have hRawIncrement :=
    source_radiusCylinder_small_observation_outer_mass_increment
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
      hOuterSize hBLower hBUpper
  change radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv b) ≤
    648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2 at hRawIncrement
  have hIncrement :
      radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv b) ≤
        CκK*(M/ell+E) := hRawIncrement.trans hProfileBound

  have hRawLower :=
    source_radiusCylinder_small_observation_late_boundary_mass_lower_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hOuterSize
  change κ*(Internal.boundaryTrace C F.m C.a0-(1+K)*E-Q^2*M^2/C.radius) ≤
      radiusCylinderChartMass F C s s at hRawLower
  have hMassRadiusNonneg : 0 ≤ M^2/C.radius := div_nonneg (sq_nonneg M) hRadius.le
  have hInnerCompare :
      Internal.boundaryTrace C F.m C.a0-CκK*(E+M^2/C.radius) ≤
        Internal.boundaryTrace C F.m C.a0-(1+K)*E-Q^2*M^2/C.radius := by
    have hErrCompare :
        (1+K)*E+Q^2*(M^2/C.radius) ≤ CκK*E+CκK*(M^2/C.radius) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hLocalizationMassCoeff hENonneg)
        (mul_le_mul_of_nonneg_right hLocalizationQCoeff hMassRadiusNonneg)
    calc
      Internal.boundaryTrace C F.m C.a0-CκK*(E+M^2/C.radius) =
          Internal.boundaryTrace C F.m C.a0-(CκK*E+CκK*(M^2/C.radius)) := by ring
      _ ≤ Internal.boundaryTrace C F.m C.a0-
          ((1+K)*E+Q^2*(M^2/C.radius)) := sub_le_sub_left hErrCompare _
      _ = Internal.boundaryTrace C F.m C.a0-(1+K)*E-Q^2*M^2/C.radius := by ring
  have hLowerComparison := mul_le_mul_of_nonneg_left hInnerCompare hκ.le
  exact ⟨hIncrement,hLowerComparison.trans hRawLower⟩

end ExtensionPrinciple.Proofs
