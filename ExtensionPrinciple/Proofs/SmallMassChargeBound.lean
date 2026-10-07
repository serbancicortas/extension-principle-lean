import ExtensionPrinciple.Proofs.SmallMassRadialMassDerivative
import ExtensionPrinciple.Proofs.SmallMassAnnulusCoordinates
import ExtensionPrinciple.Proofs.SmallMassAnnulusMassIntegral
import ExtensionPrinciple.Proofs.SmallMassAnnulusNoiseEnergy
import ExtensionPrinciple.Proofs.SmallMassAnnulusPrimitiveEnergy
import ExtensionPrinciple.Proofs.SmallMassAnnulusBoundaryEnergy
import ExtensionPrinciple.Proofs.WeightedRadiusPrimitive
import Mathlib.Tactic

/-! The source annular coercivity and charge bound, latest TeX 1388–1400.
The annulus-size premise is temporary branch data discharged by the later
small-mass argument, not a root estimate. All three noise energies and the
annular mass cap are produced from the source providers below. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The coefficient of the three source-controlled annular noise terms. -/
def smallMassAnnulusNoiseConstant (κ K : ℝ) : ℝ :=
  (3*κ/2) *
    (2 + K*Real.log 2 +
      (3/8192)*(smallMassThetaDecompositionConstant K)^2)

/-- The source-controlled uniform charge coefficient. -/
def smallMassAnnulusChargeConstant (κ K : ℝ) : ℝ :=
  Real.sqrt (256*(1+smallMassAnnulusNoiseConstant κ K)/κ)

theorem smallMassAnnulusNoiseConstant_pos {κ K : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) :
    0 < smallMassAnnulusNoiseConstant κ K := by
  unfold smallMassAnnulusNoiseConstant
  have hTheta : 0 < smallMassThetaDecompositionConstant K :=
    smallMassThetaDecompositionConstant_pos hK
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem smallMassAnnulusChargeConstant_pos {κ K : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) :
    0 < smallMassAnnulusChargeConstant κ K := by
  unfold smallMassAnnulusChargeConstant
  have hNoise : 0 < smallMassAnnulusNoiseConstant κ K :=
    smallMassAnnulusNoiseConstant_pos hκ hK
  positivity

/-- On the actual late source annulus, the interior mass controls the
boundary charge. The first conclusion is the integrated coercivity estimate;
the second is its uniform charge consequence using the source observation
budget. -/
theorem source_radiusCylinder_small_observation_annulus_charge_bound
    {ui κ K δ s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
    (hSize : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    M ≥ κ*(radiusCylinderBoundaryCoefficient F C c s)^2/(8*b0) -
      smallMassAnnulusNoiseConstant κ K*E ∧
    |radiusCylinderBoundaryCoefficient F C c s| ≤
      smallMassAnnulusChargeConstant κ K*M := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let I := Set.Icc b0 (2*b0)
  let a := radiusCylinderBoundaryCoefficient F C c
  let β := radiusCylinderChartRadialBoundary F C c
  let rate := fun t => radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)
  let d := fun R => rate (inv R)
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let thetaNoise := fun R =>
    smallMassThetaDecompositionConstant K*M*Real.sqrt E*R^(-(3:ℝ)/2)
  let boundaryNoise := fun R => (β (inv R)/d R)^2
  let primitiveNoise := fun R => (D (s,inv R)/R)^2
  let profileNoise := fun R => (thetaNoise R)^2
  let density := fun R =>
    (1-mu F (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C (inv R))) *
      (scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
        (radiusCylinderIncomingTimeInverse F C (inv R)))^2 / 2
  let lower := fun R =>
    κ*(a s)^2/4*R^(-(2:ℝ)) - (3*κ/2)*
      (boundaryNoise R+primitiveNoise R+profileNoise R)
  change M ≥ κ*(a s)^2/(8*b0)-smallMassAnnulusNoiseConstant κ K*E ∧
    |a s| ≤ smallMassAnnulusChargeConstant κ K*M

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hSize64 : 64*M ≤ C.radius := by simpa only [M] using hSize
  have h2b0 : 2*b0 ≤ C.radius := by
    dsimp [b0]
    nlinarith [hSize64]
  have hb0le2 : b0 ≤ 2*b0 := by linarith [hb0]
  have hSizeCoordinates : b0 ≤ C.radius := hb0le2.trans h2b0
  have hCoordinates := source_radiusCylinder_small_observation_annulus_coordinates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates
  have hMassIntegral := source_radiusCylinder_small_observation_annulus_mass_integral
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates
  have hBoundaryEnergy := source_radiusCylinder_small_observation_annulus_boundary_energy
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize64
  have hPrimitiveEnergy := source_radiusCylinder_small_observation_annulus_primitive_energy
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize64

  have hTNonneg : 0 ≤ radiusCylinderBoundaryTime F C C.a1 := hs.1.trans hs.2
  have hObservationBudget := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c ⟨hTNonneg,le_rfl⟩
  have hE : 0 ≤ E :=
    le_trans
      (intervalIntegral.integral_nonneg hTNonneg
        (fun σ _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c σ)))
      hObservationBudget
  have hProfileEnergy := intervalIntegral_remainder_profile_sq_le
    (C := smallMassThetaDecompositionConstant K) hM hE

  have hM0 : 0 ≤ Internal.boundaryTrace C F.m C.a0 := hMass.le
  have hDeltaLeOne : δ ≤ 1 := by
    have hDen : 0 < 16*K := by positivity
    have hFrac : 1/(16*K) ≤ 1 :=
      (div_le_iff₀ hDen).2 (by nlinarith [hK])
    exact hδ.trans hFrac
  have hMCap : Internal.boundaryTrace C F.m C.a0 ≤ M := by
    dsimp [M]
    have hInvNonneg : 0 ≤ κ⁻¹ := (inv_pos.mpr hκ).le
    have hFactor : 1 ≤ 2+κ⁻¹ := by linarith
    calc
      Internal.boundaryTrace C F.m C.a0 =
          1*Internal.boundaryTrace C F.m C.a0 := by ring
      _ ≤ (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0 :=
        mul_le_mul_of_nonneg_right hFactor hM0
  have hELeM : E ≤ M := by
    have hELeMass : E ≤ Internal.boundaryTrace C F.m C.a0 := by
      dsimp [E]
      calc
        Internal.boundaryObservation F C c C.a0 C.a1 ≤
            δ*Internal.boundaryTrace C F.m C.a0 := hObservation
        _ ≤ Internal.boundaryTrace C F.m C.a0 := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hDeltaLeOne hM0)
    exact hELeMass.trans hMCap

  have hRadialIntegral :
      (∫ R in b0..2*b0, R^(-(2:ℝ))) = 1/(2*b0) := by
    have hRpos : ∀ R ∈ I, 0 < R := by
      intro R hR
      exact lt_of_lt_of_le hb0 hR.1
    have hPrimitive := intervalIntegral_weighted_radius_rpow
      (q := (1:ℝ)) (a := b0) (b := 2*b0) hb0le2
      continuousOn_id continuousOn_const hRpos
      (fun R _ => hasDerivWithinAt_id R I) (by norm_num : (1:ℝ)<2)
    have hPrimitive' :
        (∫ R in b0..2*b0, R^(-(2:ℝ))) =
          (b0^(-(1:ℝ))-(2*b0)^(-(1:ℝ))) := by
      simpa only [id_def, one_mul, show (1:ℝ)-3=-(2:ℝ) by norm_num,
        show (1:ℝ)-2=-(1:ℝ) by norm_num,
        show (2:ℝ)-1=1 by norm_num, div_one] using hPrimitive
    rw [hPrimitive']
    rw [Real.rpow_neg hb0.le (1:ℝ), Real.rpow_one,
      Real.rpow_neg (by positivity : 0 ≤ 2*b0) (1:ℝ), Real.rpow_one]
    field_simp [ne_of_gt hb0] <;> ring

  have hBetaContinuousFull := radiusCylinder_chartObservation_fields_continuousOn
    hSource hC c
  have hAxisNonneg := radiusCylinder_late_axis_nonnegative hSource hC hGeometry hs
    (by
      have hStep : K*C.radius ≤ (K+2)*C.radius := by nlinarith [hC.2.1]
      exact hStep.trans hLate)
  have hAnnulusSub : I ⊆ Set.Icc b0 C.radius := by
    intro R hR
    exact ⟨hR.1,hR.2.trans h2b0⟩
  have hInvMap : ContinuousOn (fun R => (s,inv R)) I :=
    continuousOn_const.prodMk (hCoordinates.2.2.1.mono hAnnulusSub)
  have hMapRegion : Set.MapsTo (fun R => (s,inv R)) I
      (smallMassVolterraRegion ui F C K b0) := by
    intro R hR
    exact (hCoordinates.2.1 R (hAnnulusSub hR)).2.2
  have hBetaContinuous : ContinuousOn (fun R => β (inv R)) I := by
    have hBetaOn : ContinuousOn β
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
      simpa only [β] using hBetaContinuousFull.1
    have hInvRange : ∀ R ∈ I, inv R ∈
        Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
      intro R hR
      have hInv := (hCoordinates.2.1 R (hAnnulusSub hR)).1
      exact ⟨hAxisNonneg.trans hInv.1,hInv.2.trans hs.2⟩
    exact hBetaOn.comp (hCoordinates.2.2.1.mono hAnnulusSub) hInvRange
  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hs
  have hRateContinuous : ContinuousOn d I := by
    have hRateI : ContinuousOn rate (Set.Icc γ s) := by
      simpa only [rate] using hRadial.2.2.2.2.2.2
    exact hRateI.comp (hCoordinates.2.2.1.mono hAnnulusSub)
      (fun R hR => (hCoordinates.2.1 R (hAnnulusSub hR)).1)
  have hRatePositive : ∀ R ∈ I, 0 < d R := by
    intro R hR
    have hInv := (hCoordinates.2.1 R (hAnnulusSub hR)).1
    exact (hRadial.2.2.2.2.2.1 (inv R) hInv).2
  have hBoundaryNoiseContinuous : ContinuousOn boundaryNoise I := by
    dsimp [boundaryNoise]
    exact ((hBetaContinuous.div hRateContinuous
      (fun R hR => ne_of_gt (hRatePositive R hR))).pow 2)

  have hSourceRegularity := source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
    hSource hC hGeometry hK hb0 c
  have hDContinuous : ContinuousOn (fun R => D (s,inv R)) I := by
    have hDcomp := hSourceRegularity.2.comp hInvMap hMapRegion
    simpa only [Function.comp_def] using hDcomp
  have hRadiusPos : ∀ R ∈ I, 0 < R := by
    intro R hR
    exact lt_of_lt_of_le hb0 hR.1
  have hPrimitiveNoiseContinuous : ContinuousOn primitiveNoise I := by
    dsimp [primitiveNoise]
    exact ((hDContinuous.div continuousOn_id
      (fun R hR => ne_of_gt (hRadiusPos R hR))).pow 2)
  have hThetaContinuous : ContinuousOn thetaNoise I := by
    have hRpow : ContinuousOn (fun R : ℝ => R^(-(3:ℝ)/2)) I :=
      continuousOn_id.rpow_const (fun R hR => Or.inl (ne_of_gt (hRadiusPos R hR)))
    change ContinuousOn (fun R => (smallMassThetaDecompositionConstant K*M*
      Real.sqrt E)*R^(-(3:ℝ)/2)) I
    exact continuousOn_const.mul hRpow
  have hProfileNoiseContinuous : ContinuousOn profileNoise I := by
    dsimp [profileNoise]
    exact hThetaContinuous.pow 2
  have hRpow2Continuous : ContinuousOn (fun R : ℝ => R^(-(2:ℝ))) I :=
    continuousOn_id.rpow_const
      (fun R hR => Or.inl (ne_of_gt (hRadiusPos R hR)))
  have hLeadingContinuous : ContinuousOn
      (fun R => κ*(a s)^2/4*R^(-(2:ℝ))) I :=
    continuousOn_const.mul hRpow2Continuous
  have hWeightedNoiseContinuous : ContinuousOn
      (fun R => (3*κ/2)*
        (boundaryNoise R+primitiveNoise R+profileNoise R)) I :=
    continuousOn_const.mul
      ((hBoundaryNoiseContinuous.add hPrimitiveNoiseContinuous).add
        hProfileNoiseContinuous)
  have hBoundaryNoiseIntegrable : IntervalIntegrable boundaryNoise volume b0 (2*b0) :=
    hBoundaryNoiseContinuous.intervalIntegrable_of_Icc hb0le2
  have hPrimitiveNoiseIntegrable : IntervalIntegrable primitiveNoise volume b0 (2*b0) :=
    hPrimitiveNoiseContinuous.intervalIntegrable_of_Icc hb0le2
  have hProfileNoiseIntegrable : IntervalIntegrable profileNoise volume b0 (2*b0) :=
    hProfileNoiseContinuous.intervalIntegrable_of_Icc hb0le2
  have hLeadingIntegrable :
      IntervalIntegrable (fun R => κ*(a s)^2/4*R^(-(2:ℝ))) volume b0 (2*b0) :=
    hLeadingContinuous.intervalIntegrable_of_Icc hb0le2
  have hWeightedNoiseIntegrable :
      IntervalIntegrable (fun R => (3*κ/2)*
        (boundaryNoise R+primitiveNoise R+profileNoise R)) volume b0 (2*b0) :=
    hWeightedNoiseContinuous.intervalIntegrable_of_Icc hb0le2

  have hBoundaryEnergy' : (∫ R in b0..2*b0, boundaryNoise R) ≤ 2*E := by
    simpa only [boundaryNoise,d,E] using hBoundaryEnergy
  have hPrimitiveEnergy' : (∫ R in b0..2*b0, primitiveNoise R) ≤
      K*Real.log 2*E := by
    simpa only [primitiveNoise,D,E] using hPrimitiveEnergy
  have hProfileEnergy' : (∫ R in b0..2*b0, profileNoise R) ≤
      (3/8192:ℝ)*(smallMassThetaDecompositionConstant K)^2*E := by
    have hProfileEnergyEndpoints := hProfileEnergy
    have hB0 : (32:ℝ)*M=b0 := by rfl
    have hTwoB0 : (64:ℝ)*M=2*b0 := by dsimp [b0]; ring
    rw [hB0,hTwoB0] at hProfileEnergyEndpoints
    simpa only [profileNoise,thetaNoise] using hProfileEnergyEndpoints

  have hLowerContinuous : ContinuousOn lower I := by
    dsimp [lower]
    exact hLeadingContinuous.sub hWeightedNoiseContinuous
  have hMassCalc := source_radiusCylinder_small_observation_annulus_mass_calculus
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates
  have hDensityContinuous : ContinuousOn density I := hMassCalc.2.1.mono hAnnulusSub
  have hPointwise : ∀ R ∈ I, lower R ≤ density R := by
    intro R hR
    have hCoord := hCoordinates.2.1 R (hAnnulusSub hR)
    have hp := hCoord.2.2
    have hCoercive := source_smallMassVolterra_chartMass_coercive_derivative
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
    have hRight : row (inv R) = R := by
      simpa only [row,inv] using hCoord.2.1
    have hAt : density R ≥ κ/2*((a s)^2/(2*(row (inv R))^2) -
      3*(β (inv R)/d R)^2-3*(D (s,inv R)/row (inv R))^2-
      3*(smallMassThetaDecompositionConstant K*M*Real.sqrt E*
        (row (inv R))^(-(3:ℝ)/2))^2) := by
      simpa only [density,inv] using hCoercive.2
    rw [hRight] at hAt
    have hLowerEq :
        lower R = κ/2*((a s)^2/(2*R^2)-
          3*(β (inv R)/d R)^2-3*(D (s,inv R)/R)^2-
          3*(thetaNoise R)^2) := by
      dsimp [lower,boundaryNoise,primitiveNoise,profileNoise]
      have hPow : R^(-(2:ℝ)) = 1/R^2 := by
        rw [Real.rpow_neg (hRadiusPos R hR).le (2:ℝ), Real.rpow_two]
        simpa only [one_div]
      rw [hPow]
      dsimp [thetaNoise]
      field_simp [ne_of_gt (hRadiusPos R hR)] <;> ring
    rw [hLowerEq]
    exact hAt

  have hLowerIntegrable : IntervalIntegrable lower volume b0 (2*b0) :=
    hLowerContinuous.intervalIntegrable_of_Icc hb0le2
  have hDensityIntegrable : IntervalIntegrable density volume b0 (2*b0) :=
    hDensityContinuous.intervalIntegrable_of_Icc hb0le2
  have hComparison := intervalIntegral.integral_mono_on hb0le2
    hLowerIntegrable hDensityIntegrable hPointwise
  have hMassCapAtAnnulus :=
    hMassIntegral b0 (2*b0) le_rfl hb0le2 h2b0
  have hMassUpper : (∫ R in b0..2*b0, density R) ≤ M :=
    hMassCapAtAnnulus.2.2
  have hNoiseSum :
      (∫ R in b0..2*b0, boundaryNoise R) +
        (∫ R in b0..2*b0, primitiveNoise R) +
        (∫ R in b0..2*b0, profileNoise R) ≤
      (2+K*Real.log 2+
        (3/8192:ℝ)*(smallMassThetaDecompositionConstant K)^2)*E := by
    have hsum := add_le_add hBoundaryEnergy' hPrimitiveEnergy'
    have hsum' := add_le_add hsum hProfileEnergy'
    calc
      _ ≤ 2*E+(K*Real.log 2*E)+
          ((3/8192:ℝ)*(smallMassThetaDecompositionConstant K)^2*E) := by
        simpa only [add_assoc] using hsum'
      _ = (2+K*Real.log 2+
          (3/8192:ℝ)*(smallMassThetaDecompositionConstant K)^2)*E := by ring

  have hLowerIntegral :
      (∫ R in b0..2*b0, lower R) =
        κ*(a s)^2/(8*b0) - (3*κ/2)*
          ((∫ R in b0..2*b0, boundaryNoise R) +
            (∫ R in b0..2*b0, primitiveNoise R) +
            (∫ R in b0..2*b0, profileNoise R)) := by
    have hLeading :
        (∫ R in b0..2*b0, κ*(a s)^2/4*R^(-(2:ℝ))) =
          κ*(a s)^2/4*(∫ R in b0..2*b0, R^(-(2:ℝ))) := by
      rw [intervalIntegral.integral_const_mul]
    have hNoise :
        (∫ R in b0..2*b0, (3*κ/2)*
          (boundaryNoise R+primitiveNoise R+profileNoise R)) =
          (3*κ/2)*
            ((∫ R in b0..2*b0, boundaryNoise R)+
              (∫ R in b0..2*b0, primitiveNoise R)+
              (∫ R in b0..2*b0, profileNoise R)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (hBoundaryNoiseIntegrable.add hPrimitiveNoiseIntegrable)
          hProfileNoiseIntegrable,
        intervalIntegral.integral_add
          hBoundaryNoiseIntegrable hPrimitiveNoiseIntegrable]
    dsimp [lower]
    rw [intervalIntegral.integral_sub hLeadingIntegrable hWeightedNoiseIntegrable,
      hLeading,hNoise,hRadialIntegral]
    field_simp [ne_of_gt hb0] <;> ring
  have hNoiseCoefficientNonneg : 0 ≤ 3*κ/2 := by positivity
  have hNoiseScaled := mul_le_mul_of_nonneg_left hNoiseSum hNoiseCoefficientNonneg
  have hNoiseCoefficientIdentity :
      smallMassAnnulusNoiseConstant κ K*E =
        (3*κ/2)*( (2+K*Real.log 2+
          (3/8192:ℝ)*(smallMassThetaDecompositionConstant K)^2)*E) := by
    unfold smallMassAnnulusNoiseConstant
    ring
  have hLowerBound :
      κ*(a s)^2/(8*b0)-smallMassAnnulusNoiseConstant κ K*E ≤
        ∫ R in b0..2*b0, lower R := by
    rw [hLowerIntegral,hNoiseCoefficientIdentity]
    nlinarith [hNoiseScaled]
  have hCoerciveMass :
      M ≥ κ*(a s)^2/(8*b0)-smallMassAnnulusNoiseConstant κ K*E :=
    hLowerBound.trans (hComparison.trans hMassUpper)
  have hIntegratedLower :
      κ*(a s)^2/(8*b0)-smallMassAnnulusNoiseConstant κ K*E ≤ M :=
    hCoerciveMass

  have hNoiseNonneg : 0 ≤ smallMassAnnulusNoiseConstant κ K :=
    (smallMassAnnulusNoiseConstant_pos hκ hK).le
  have hChargeSquare : (a s)^2 ≤
      (256*(1+smallMassAnnulusNoiseConstant κ K)/κ)*M^2 := by
    have hELe : smallMassAnnulusNoiseConstant κ K*E ≤
        smallMassAnnulusNoiseConstant κ K*M :=
      mul_le_mul_of_nonneg_left hELeM hNoiseNonneg
    have hLeadingCoefficient :
        κ*(a s)^2/(8*b0) = κ*(a s)^2/(256*M) := by
      dsimp [b0]
      ring
    have hIntegratedLower' := hIntegratedLower
    rw [hLeadingCoefficient] at hIntegratedLower'
    have hCore : κ*(a s)^2/(256*M) ≤
        (1+smallMassAnnulusNoiseConstant κ K)*M := by
      linarith only [hIntegratedLower',hELe]
    have hNumerator :
        κ*(a s)^2 ≤ ((1+smallMassAnnulusNoiseConstant κ K)*M)*(256*M) :=
      (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<256) hM)).mp hCore
    have hDivide := div_le_div_of_nonneg_right hNumerator hκ.le
    have hLeft : (κ*(a s)^2)/κ = (a s)^2 := by
      field_simp [ne_of_gt hκ]
    have hRight :
        (((1+smallMassAnnulusNoiseConstant κ K)*M)*(256*M))/κ =
          (256*(1+smallMassAnnulusNoiseConstant κ K)/κ)*M^2 := by ring
    rw [hLeft,hRight] at hDivide
    exact hDivide

  have hRadicandNonneg :
      0 ≤ 256*(1+smallMassAnnulusNoiseConstant κ K)/κ := by positivity
  have hSquareRootBound :
      |a s| ≤ Real.sqrt (256*(1+smallMassAnnulusNoiseConstant κ K)/κ)*M := by
    have hBoundNonneg :
        0 ≤ Real.sqrt (256*(1+smallMassAnnulusNoiseConstant κ K)/κ)*M :=
      mul_nonneg (Real.sqrt_nonneg (256*(1+smallMassAnnulusNoiseConstant κ K)/κ)) hM.le
    have hAbsSq : |a s|^2 ≤
        (256*(1+smallMassAnnulusNoiseConstant κ K)/κ)*M^2 := by
      simpa only [sq_abs] using hChargeSquare
    apply (sq_le_sq₀ (abs_nonneg (a s)) hBoundNonneg).mp
    simpa only [mul_pow, Real.sq_sqrt hRadicandNonneg] using hAbsSq
  refine ⟨hCoerciveMass, ?_⟩
  simpa only [smallMassAnnulusChargeConstant] using hSquareRootBound

end ExtensionPrinciple.Proofs
