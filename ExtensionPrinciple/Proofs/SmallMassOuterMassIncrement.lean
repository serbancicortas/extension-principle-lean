import ExtensionPrinciple.Proofs.SmallMassScalarUpperBound
import ExtensionPrinciple.Proofs.OuterLeadingProfileEnergy
import ExtensionPrinciple.Proofs.SmallMassOuterBoundaryEnergy
import ExtensionPrinciple.Proofs.CylinderHardyPrimitive
import ExtensionPrinciple.Proofs.OuterAnnulusNoiseEnergy
import ExtensionPrinciple.Proofs.SmallMassAnnulusMassIntegral
import ExtensionPrinciple.Proofs.SmallMassAnnulusCoordinates
import ExtensionPrinciple.Proofs.SmallMassRadialMassDerivative
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import Mathlib.Tactic

/-! The source-controlled mass increment on an outer late annulus, latest
TeX 1421–1430. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The actual radial mass increase across a late source annulus is bounded
by the charge, observation, and remainder-profile contributions. -/
theorem source_radiusCylinder_small_observation_outer_mass_increment
    {ui κ K δ s b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
    (hSize : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius)
    (hb : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ b)
    (hbL : b ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let Q := smallMassAnnulusChargeConstant κ K
    let Cθ := smallMassThetaDecompositionConstant K
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    radiusCylinderChartMass F C s s - radiusCylinderChartMass F C s (inv b) ≤
      648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Q := smallMassAnnulusChargeConstant κ K
  let Cθ := smallMassThetaDecompositionConstant K
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let I := Set.Icc (32*M) C.radius
  let annulus := Set.Icc b C.radius
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C
  let mpull := fun R => radiusCylinderChartMass F C s (inv R)
  let density := fun R =>
    (1-mu F u (v (inv R)))*(scalarRatio F u (v (inv R)))^2/2
  let β := radiusCylinderChartRadialBoundary F C c
  let rate := fun t => radiusCylinderIncomingRate F C u (v t)
  let d := fun R => rate (inv R)
  let P := fun t => ∫ σ in γ..t, β σ
  let leading := fun R => (18*Q*M/R)^2
  let boundaryNoise := fun R => (β (inv R)/d R)^2
  let primitiveNoise := fun R => (P (inv R)/R)^2
  let profileNoise := fun R => (Cθ*M*Real.sqrt E*R^(-(3:ℝ)/2))^2
  let terms := fun R =>
    (leading R+boundaryNoise R)+(primitiveNoise R+profileNoise R)
  let upperDensity := fun R => 2*terms R
  change radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv b) ≤
    648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hB0 : 0 < 32*M := by positivity
  have hRadius : 0 < C.radius := hC.2.1
  have hBL : b ≤ C.radius := hbL
  have hBPos : 0 < b := lt_of_lt_of_le hB0 hb
  have hSizeCoordinates : 32*M ≤ C.radius := hb.trans hbL
  have hSizeCoordinates' :
      32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius := by
    simpa only [M] using hSizeCoordinates
  have hSize64 :
      64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius := hSize
  have hAnnulusSubset : annulus ⊆ I := by
    intro R hR
    exact ⟨hb.trans hR.1,hR.2⟩

  have hCoordinates := source_radiusCylinder_small_observation_annulus_coordinates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates'
  have hMassCalculus := source_radiusCylinder_small_observation_annulus_mass_calculus
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates'
  have hMassIntegral := source_radiusCylinder_small_observation_annulus_mass_integral
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate
    hSizeCoordinates'
  have hMassEquation :
      (∫ R in b..C.radius, density R) = mpull C.radius-mpull b := by
    have h := hMassIntegral b C.radius (by simpa only [M] using hb)
      hBL le_rfl
    exact h.1

  have hEndpointData := hCoordinates.2.1 C.radius ⟨hSizeCoordinates,le_rfl⟩
  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hs
  have hγs : γ < s := by simpa only [γ] using hRadial.1
  have hRowTop : row s = C.radius := by simpa only [row] using hRadial.2.2.1
  have hRowStrict : StrictMonoOn row (Set.Icc γ s) := by
    simpa only [row] using hRadial.2.2.2.2.1
  have hEndpointRow : row (inv C.radius) = C.radius := by
    simpa only [inv,row] using hEndpointData.2.1
  have hEndpoint : inv C.radius = s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hInvLt | hInvGt
    · have hOrder := hRowStrict hEndpointData.1 ⟨hγs.le,le_rfl⟩ hInvLt
      rw [hEndpointRow,hRowTop] at hOrder
      exact (lt_irrefl C.radius) hOrder
    · have hOrder := hRowStrict ⟨hγs.le,le_rfl⟩ hEndpointData.1 hInvGt
      rw [hRowTop,hEndpointRow] at hOrder
      exact (lt_irrefl C.radius) hOrder
  have hMassDifference :
      radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv b) =
        ∫ R in b..C.radius, density R := by
    change (∫ R in b..C.radius, density R) =
      radiusCylinderChartMass F C s (inv C.radius)-
        radiusCylinderChartMass F C s (inv b) at hMassEquation
    rw [hEndpoint] at hMassEquation
    exact hMassEquation.symm

  have hTimeNonneg : 0 ≤ radiusCylinderBoundaryTime F C C.a1 := hs.1.trans hs.2
  have hTimePoint : radiusCylinderBoundaryTime F C C.a1 ∈
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := ⟨hTimeNonneg,le_rfl⟩
  have hObservationBudget := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c hTimePoint
  have hENonneg : 0 ≤ E := by
    dsimp [E]
    exact (intervalIntegral.integral_nonneg hTimeNonneg
      (fun t _ => sq_nonneg (β t))).trans hObservationBudget

  have hBetaFields := radiusCylinder_chartObservation_fields_continuousOn hSource hC c
  have hBetaContinuous : ContinuousOn β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
    simpa only [β] using hBetaFields.1
  have hLateK : K*C.radius ≤ s := by
    have hStep : K*C.radius ≤ (K+2)*C.radius := by nlinarith [hRadius]
    exact hStep.trans hLate
  have hAxisNonneg : 0 ≤ γ := by
    simpa only [γ] using radiusCylinder_late_axis_nonnegative hSource hC hGeometry hs hLateK
  have hAxisSubset : Set.Icc γ s ⊆
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro t ht
    exact ⟨hAxisNonneg.trans ht.1,ht.2.trans hs.2⟩
  have hBetaJ : ContinuousOn β (Set.Icc γ s) := hBetaContinuous.mono hAxisSubset
  have hBetaIntegral : IntervalIntegrable β volume γ s :=
    hBetaJ.intervalIntegrable_of_Icc hγs.le
  have hPrimitiveContinuous : ContinuousOn P (Set.Icc γ s) := by
    change ContinuousOn P (Set.Icc γ s)
    rw [← Set.uIcc_of_le hγs.le]
    exact intervalIntegral.continuousOn_primitive_interval' hBetaIntegral
      Set.left_mem_uIcc

  have hInverseContinuous : ContinuousOn inv I := hCoordinates.2.2.1
  have hInverseRow : ∀ R ∈ I,
      inv R ∈ Set.Icc γ s ∧ row (inv R)=R ∧ (s,inv R)∈
        smallMassVolterraRegion ui F C K (32*M) := by
    intro R hR
    have h := hCoordinates.2.1 R hR
    simpa only [M] using h
  have hInverseAnnulus : ∀ R ∈ annulus, inv R ∈ Set.Icc γ s := by
    intro R hR
    exact (hInverseRow R (hAnnulusSubset hR)).1
  have hInverseObservation : ∀ R ∈ annulus,
      inv R ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro R hR
    exact hAxisSubset (hInverseAnnulus R hR)
  have hInverseAnnulusContinuous : ContinuousOn inv annulus :=
    hInverseContinuous.mono hAnnulusSubset

  have hBetaInverseRaw := hBetaContinuous.comp hInverseAnnulusContinuous hInverseObservation
  have hBetaInverse : ContinuousOn (fun R => β (inv R)) annulus := by
    simpa only [Function.comp_def] using hBetaInverseRaw
  have hRadialRateContinuous : ContinuousOn rate (Set.Icc γ s) := by
    simpa only [rate,u,v] using hRadial.2.2.2.2.2.2
  have hRateInverseRaw := hRadialRateContinuous.comp hInverseAnnulusContinuous hInverseAnnulus
  have hRateInverse : ContinuousOn d annulus := by
    simpa only [Function.comp_def,d] using hRateInverseRaw
  have hRatePositive : ∀ R ∈ annulus, 0 < d R := by
    intro R hR
    have hAt := (hRadial.2.2.2.2.2.1 (inv R) (hInverseAnnulus R hR)).2
    simpa only [d,rate,u,v] using hAt
  have hBoundaryContinuous : ContinuousOn boundaryNoise annulus := by
    dsimp [boundaryNoise]
    exact (hBetaInverse.div hRateInverse
      (fun R hR => ne_of_gt (hRatePositive R hR))).pow 2

  have hPrimitiveInverseRaw := hPrimitiveContinuous.comp
    hInverseAnnulusContinuous hInverseAnnulus
  have hPrimitiveInverse : ContinuousOn (fun R => P (inv R)) annulus := by
    simpa only [Function.comp_def] using hPrimitiveInverseRaw
  have hPrimitiveContinuousAnnulus : ContinuousOn primitiveNoise annulus := by
    dsimp [primitiveNoise]
    exact (hPrimitiveInverse.div continuousOn_id
      (fun R hR => ne_of_gt (lt_of_lt_of_le hBPos hR.1))).pow 2

  have hRadiusPowerContinuous :
      ContinuousOn (fun R : ℝ => R^(-(3:ℝ)/2)) annulus :=
    continuousOn_id.rpow_const
      (fun R hR => Or.inl (ne_of_gt (lt_of_lt_of_le hBPos hR.1)))
  have hProfileContinuous : ContinuousOn profileNoise annulus := by
    dsimp [profileNoise]
    have hBase : ContinuousOn
        (fun R => (Cθ*M*Real.sqrt E)*R^(-(3:ℝ)/2)) annulus :=
      continuousOn_const.mul hRadiusPowerContinuous
    exact hBase.pow 2
  have hLeadContinuous : ContinuousOn leading annulus := by
    dsimp [leading]
    exact (continuousOn_const.div continuousOn_id
      (fun R hR => ne_of_gt (lt_of_lt_of_le hBPos hR.1))).pow 2
  have hTermsContinuous : ContinuousOn terms annulus := by
    dsimp [terms]
    exact (hLeadContinuous.add hBoundaryContinuous).add
      (hPrimitiveContinuousAnnulus.add hProfileContinuous)
  have hUpperContinuous : ContinuousOn upperDensity annulus := by
    dsimp [upperDensity]
    exact (continuousOn_const.mul hTermsContinuous)

  have hScalarJoint := (source_ratios_C1On hSource).1.continuousOn
  have hChartInverseContinuous := hCoordinates.2.2.2.1
  have hChartPoints : ∀ R ∈ annulus,
      radiusCylinderChartInverse F C (s,inv R) ∈ (originalTriangle ui).points := by
    intro R hR
    exact (hCoordinates.2.2.2.2 R (hAnnulusSubset hR)).1
  have hChartInverseAnnulusContinuous :
      ContinuousOn (fun R => radiusCylinderChartInverse F C (s,inv R)) annulus :=
    hChartInverseContinuous.mono hAnnulusSubset
  have hScalarComposition := hScalarJoint.comp hChartInverseAnnulusContinuous hChartPoints
  have hScalarContinuous :
      ContinuousOn (fun R => scalarRatio F u (v (inv R))) annulus := by
    simpa only [Function.comp_def,radiusCylinderChartInverse,u,v] using hScalarComposition
  let scalarSq := fun R => (scalarRatio F u (v (inv R)))^2

  have hDensityContinuous : ContinuousOn density annulus :=
    hMassCalculus.2.1.mono hAnnulusSubset
  have hDensityIntegrable : IntervalIntegrable density volume b C.radius :=
    hDensityContinuous.intervalIntegrable_of_Icc hbL
  have hUpperIntegrable : IntervalIntegrable upperDensity volume b C.radius :=
    hUpperContinuous.intervalIntegrable_of_Icc hbL

  have hMarginUpper : ∀ R ∈ annulus,
      1-mu F u (v (inv R)) ≤ 1 := by
    intro R hR
    have hSigns := hSource.2.2.1
      (radiusCylinderChartInverse F C (s,inv R)) (hChartPoints R hR)
    exact sub_le_self 1 hSigns.2.2.1
  have hPointwise : ∀ R ∈ annulus, density R ≤ upperDensity R := by
    intro R hR
    have hAt := hInverseRow R (hAnnulusSubset hR)
    have hpR := hAt.2.2
    have hScalarBound := source_radiusCylinder_small_observation_scalar_square_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize hpR
    have hScalarSqBound : scalarSq R ≤ 4*terms R := by
      change (scalarRatio F u (v (inv R)))^2 ≤
        4*((18*Q*M/(row (inv R)))^2+
          (β (inv R)/d R)^2+(P (inv R)/row (inv R))^2+
          (Cθ*M*Real.sqrt E*(row (inv R))^(-(3:ℝ)/2))^2) at hScalarBound
      rw [hAt.2.1] at hScalarBound
      simpa only [scalarSq,leading,boundaryNoise,primitiveNoise,profileNoise,
        terms,add_assoc] using hScalarBound
    have hFactorBound : density R ≤ scalarSq R/2 := by
      change (1-mu F u (v (inv R)))*
        (scalarRatio F u (v (inv R)))^2/2 ≤
        (scalarRatio F u (v (inv R)))^2/2
      have hProduct := mul_le_mul_of_nonneg_right
        (hMarginUpper R hR) (sq_nonneg (scalarRatio F u (v (inv R))))
      have hProduct' :
          (1-mu F u (v (inv R)))*(scalarRatio F u (v (inv R)))^2 ≤
            (scalarRatio F u (v (inv R)))^2 := by
        simpa only [one_mul] using hProduct
      exact div_le_div_of_nonneg_right hProduct' (by norm_num)
    have hScaled : scalarSq R/2 ≤ 2*terms R := by
      calc
        scalarSq R/2 ≤ (4*((leading R+boundaryNoise R)+
            (primitiveNoise R+profileNoise R)))/2 :=
          div_le_div_of_nonneg_right hScalarSqBound (by norm_num)
        _ = 2*terms R := by ring
    change density R ≤ 2*terms R
    exact hFactorBound.trans hScaled

  have hCompare := intervalIntegral.integral_mono_on hbL
    hDensityIntegrable hUpperIntegrable hPointwise
  have hLeadIntegrable : IntervalIntegrable leading volume b C.radius :=
    hLeadContinuous.intervalIntegrable_of_Icc hbL
  have hBoundaryIntegrable : IntervalIntegrable boundaryNoise volume b C.radius :=
    hBoundaryContinuous.intervalIntegrable_of_Icc hbL
  have hPrimitiveIntegrable : IntervalIntegrable primitiveNoise volume b C.radius :=
    hPrimitiveContinuousAnnulus.intervalIntegrable_of_Icc hbL
  have hProfileIntegrable : IntervalIntegrable profileNoise volume b C.radius :=
    hProfileContinuous.intervalIntegrable_of_Icc hbL
  have hUpperIntegralSplit :
      (∫ R in b..C.radius, upperDensity R) =
        2*(((∫ R in b..C.radius, leading R)+
            (∫ R in b..C.radius, boundaryNoise R))+
          ((∫ R in b..C.radius, primitiveNoise R)+
            (∫ R in b..C.radius, profileNoise R))) := by
    dsimp [upperDensity,terms]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hLeadIntegrable.add hBoundaryIntegrable)
        (hPrimitiveIntegrable.add hProfileIntegrable),
      intervalIntegral.integral_add hLeadIntegrable hBoundaryIntegrable,
      intervalIntegral.integral_add hPrimitiveIntegrable hProfileIntegrable]

  have hLeadingBound :
      (∫ R in b..C.radius, leading R) ≤ 324*Q^2*M^2/b := by
    have h := intervalIntegral_outer_leading_profile_sq_le
      (b := b) (L := C.radius) (A := 18*Q*M) hBPos hbL
    change (∫ R in b..C.radius, leading R) ≤ (18*Q*M)^2/b at h
    calc
      (∫ R in b..C.radius, leading R) ≤ (18*Q*M)^2/b := h
      _ = 324*Q^2*M^2/b := by ring
  have hBoundaryBound := source_radiusCylinder_small_observation_outer_boundary_energy
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hb hbL
  have hPrimitiveBound := source_radiusCylinder_late_primitive_hardy
    hSource hC hGeometry hK c hs hLateK hBPos hbL
  have hProfileBound := intervalIntegral_outer_remainder_profile_sq_le
    (b := b) (L := C.radius) (M := M) (E := E) (C := Cθ)
    hBPos hbL hM hENonneg
  have hTermSumBound :
      ((∫ R in b..C.radius, leading R)+
        (∫ R in b..C.radius, boundaryNoise R))+
      ((∫ R in b..C.radius, primitiveNoise R)+
        (∫ R in b..C.radius, profileNoise R)) ≤
      324*Q^2*M^2/b+2*E+4*K^2*E+Cθ^2*M^2*E/(2*b^2) := by
    have hBoundaryBound' :
        (∫ R in b..C.radius, boundaryNoise R) ≤ 2*E := by
      simpa only [M,E,γ,row,inv,β,rate,d] using hBoundaryBound
    have hPrimitiveBound' :
        (∫ R in b..C.radius, primitiveNoise R) ≤ 4*K^2*E := by
      simpa only [M,E,γ,row,inv,β,P] using hPrimitiveBound
    have hProfileBound' :
        (∫ R in b..C.radius, profileNoise R) ≤ Cθ^2*M^2*E/(2*b^2) := by
      simpa only [profileNoise] using hProfileBound
    linarith only [hLeadingBound,hBoundaryBound',hPrimitiveBound',hProfileBound']
  have hUpperBound :
      (∫ R in b..C.radius, upperDensity R) ≤
        648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2 := by
    rw [hUpperIntegralSplit]
    calc
      2*(((∫ R in b..C.radius, leading R)+
          (∫ R in b..C.radius, boundaryNoise R))+
        ((∫ R in b..C.radius, primitiveNoise R)+
          (∫ R in b..C.radius, profileNoise R))) ≤
        2*(324*Q^2*M^2/b+2*E+4*K^2*E+Cθ^2*M^2*E/(2*b^2)) :=
          mul_le_mul_of_nonneg_left hTermSumBound (by norm_num)
      _ = 648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2 := by ring

  calc
    radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv b) =
        ∫ R in b..C.radius, density R := hMassDifference
    _ ≤ ∫ R in b..C.radius, upperDensity R := hCompare
    _ ≤ 648*Q^2*M^2/b+(4+8*K^2)*E+Cθ^2*M^2*E/b^2 := hUpperBound

end ExtensionPrinciple.Proofs
