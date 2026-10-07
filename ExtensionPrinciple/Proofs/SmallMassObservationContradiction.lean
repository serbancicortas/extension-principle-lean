import ExtensionPrinciple.Proofs.SmallMassObservationParameters
import ExtensionPrinciple.Proofs.SmallMassInnerCylinderSelection
import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryEnergy
import ExtensionPrinciple.Proofs.NestedBoundaryMassCoordinates
import ExtensionPrinciple.Proofs.ThresholdOriginalObservation
import Mathlib.Tactic

/-! Original-domain small-observation contradiction, latest TeX 1491–1538.
The selected inner cylinder is an actual source cylinder; its initial mass
is identified in the outer chart before applying the literal P11 threshold. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- A sufficiently small normalized mass and a sufficiently small source
observation are incompatible on a sufficiently long original cylinder. -/
theorem source_smallMass_observation_contradiction
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ epsilon₀ delta : ℝ,
      0 < epsilon₀ ∧ 0 < delta ∧ delta ≤ 1/(16*K) ∧
      ∀ {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
        (hSource : Internal.SourceSolution (originalTriangle ui) F)
        (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
        (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
        (c : ℝ)
        (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
        (hLong : (K+4)*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1),
        Internal.boundaryTrace C F.m C.a0/C.radius ≤ epsilon₀ →
        delta*Internal.boundaryTrace C F.m C.a0 <
          Internal.boundaryObservation F C c C.a0 C.a1 := by
  obtain ⟨ell,D,epsilon₀,delta,hell,hD,hepsilon₀,hdelta,hdeltaK,hParams⟩ :=
    exists_smallMass_observation_parameters hκ hK
  refine ⟨epsilon₀,delta,hepsilon₀,hdelta,hdeltaK,?_⟩
  intro ui F C hSource hC hGeometry c hMass hLong hSmallRatio

  let A : ℝ := 2+κ⁻¹
  let B : ℝ := κ/(2*A)
  let deltaB : ℝ := κ/8
  let c0 : ℝ := thresholdPreliminaryFluxConstant deltaB
  let epsilonB : ℝ := B/ell
  let Cepsilon : ℝ := thresholdObservationDuration deltaB K epsilonB
  let eta : ℝ := thresholdObservationAmplitude c0 epsilonB Cepsilon
  let e : ℝ := thresholdObservationScale c0 epsilonB K Cepsilon eta
  let H : ℝ := 2*Cepsilon
  let q : ℝ := 1/(D*ell^2*(1+Real.log ell)^2)
  let Q : ℝ := smallMassAnnulusChargeConstant κ K
  let Cin : ℝ := smallMassVolterraIncomingDerivativeConstant K
  let Cout : ℝ := smallMassVolterraOutgoingErrorConstant K
  let chi : ℝ := 4096*(1+Q^2)*(1+Cin^2+Cout^2)
  change
    0 < epsilonB ∧ epsilonB < 1 ∧ 0 < H ∧ 0 < q ∧
      q ≤ e*ell ∧ chi*H/ell^3 < q/4 ∧
      ell*A*epsilon₀ ≤ 1/2 ∧ H*ell*A*epsilon₀ ≤ 1 ∧
      ((28+chi*H/ell^2)*delta)/A < q/4 ∧ _ at hParams
  rcases hParams with
    ⟨hEpsilonB,hEpsilonBOne,hH,hq,hqScale,hChiScale,
      hEllEpsilon,hDurationBudget,hDeltaScale,hRetained⟩

  let m₀ : ℝ := Internal.boundaryTrace C F.m C.a0
  let M : ℝ := A*m₀
  let E : ℝ := Internal.boundaryObservation F C c C.a0 C.a1
  let b : ℝ := ell*M
  let d : ℝ := Cepsilon*b
  have hRadius : 0 < C.radius := hC.2.1
  have hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1 := by
    calc
      K*C.radius ≤ (K+4)*C.radius := by
        exact mul_le_mul_of_nonneg_right (by linarith) hRadius.le
      _ ≤ Internal.boundaryDuration F C C.a0 C.a1 := hLong
  have hm₀ : 0 < m₀ := by simpa only [m₀] using hMass
  have hA : 0 < A := by dsimp [A]; positivity
  have hellPos : 0 < ell := by linarith
  have hM : 0 < M := mul_pos hA hm₀
  by_contra hNot
  have hDeltaObservation : E ≤ delta*m₀ := by
    simpa only [E,m₀] using le_of_not_gt hNot

  have hRetainedData := hRetained hSource hC hGeometry c hMass hBudget
    hSmallRatio hDeltaObservation
  change b < C.radius ∧
      ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
        (K+2)*C.radius ≤ s → κ*m₀/4 ≤
          radiusCylinderChartMass F C s
            (closedIntervalCoordinateInverse
              (radiusCylinderChartAxisTime F C s) s
              (radiusCylinderChartRadius F C s) b) at hRetainedData
  rcases hRetainedData with ⟨hbOuter,hRetainedMass⟩

  have hDurationScale : H*b ≤ C.radius := by
    change H*(ell*(A*m₀)) ≤ C.radius
    have hm₀Scaled : m₀ ≤ epsilon₀*C.radius :=
      (div_le_iff₀ hRadius).1 hSmallRatio
    calc
      H*(ell*(A*m₀)) = H*ell*A*m₀ := by ring
      _ ≤ H*ell*A*(epsilon₀*C.radius) :=
        mul_le_mul_of_nonneg_left hm₀Scaled
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity))
      _ = (H*ell*A*epsilon₀)*C.radius := by ring
      _ ≤ C.radius := by
        calc
          (H*ell*A*epsilon₀)*C.radius ≤ 1*C.radius :=
            mul_le_mul_of_nonneg_right hDurationBudget hRadius.le
          _ = C.radius := one_mul _

  have hCepsilon : 0 < Cepsilon := by
    dsimp [Cepsilon,thresholdObservationDuration]
    have hKplus : 0 < K+1 := by linarith
    exact lt_of_lt_of_le hKplus (le_max_right _ _)
  have hbPos : 0 < b := by
    dsimp [b]
    exact mul_pos (by linarith) hM
  have hd : 0 < d := mul_pos hCepsilon hbPos
  have hdUpper : 2*d ≤ C.radius := by
    dsimp [d,H]
    calc
      2*(Cepsilon*b) = (2*Cepsilon)*b := by ring
      _ = H*b := rfl
      _ ≤ C.radius := hDurationScale

  have hSize : 32*(A*m₀) ≤ b := by
    dsimp [b,M]
    exact mul_le_mul_of_nonneg_right (by linarith : (32:ℝ) ≤ ell) hM.le
  obtain ⟨C',hRadiusC',hC',hGeometry',hStart,hEnd,hStartTime,hEndTime,
      hPrefixDuration,hSpan⟩ :=
    source_smallMass_inner_cylinder_selection hSource hC hGeometry hκ hK c
      hMass hdeltaK hDeltaObservation hLong (by linarith : 0 < b)
      (le_of_lt hbOuter) hSize hd hdUpper
  have hLate : (K+2)*C.radius ≤ radiusCylinderBoundaryTime F C C'.a0 := by
    rw [hStartTime]
  have hRadiusScale : C'.radius = ell*M := by
    calc
      C'.radius = b := hRadiusC'
      _ = ell*M := rfl
  have hInnerRadiusUpper : C'.radius ≤ C.radius := by
    rw [hRadiusC']
    exact hbOuter.le
  have hDurationProfile :
      radiusCylinderBoundaryTime F C C'.a1-
        radiusCylinderBoundaryTime F C C'.a0 ≤ H*C'.radius := by
    calc
      radiusCylinderBoundaryTime F C C'.a1-
          radiusCylinderBoundaryTime F C C'.a0 ≤ 2*d := hSpan
      _ = H*C'.radius := by
        rw [hRadiusC']
        dsimp [H,d,b]
        ring

  have hRetainedAtStart := hRetainedMass
      (radiusCylinderBoundaryTime F C C'.a0)
      ⟨by
        rw [hStartTime]
        positivity,
       by
        have hDuration := radiusCylinder_boundaryDuration_eq_time_difference
          hSource hC ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
        have hZero := (radiusCylinder_chart_boundary_normalization hSource hC).1
        have hEnd : (K+4)*C.radius ≤
            radiusCylinderBoundaryTime F C C.a1 := by
          rw [hDuration] at hLong
          rw [hZero] at hLong
          simpa only [sub_zero] using hLong
        rw [hStartTime]
        nlinarith [hEnd]⟩
      (by rw [hStartTime])
  have hMassIdentity := radiusCylinder_nested_boundary_mass_chart_identity
    hSource hC hC' hStart hEnd hInnerRadiusUpper ⟨le_rfl,hC'.1.le⟩
  rw [hRadiusC'] at hMassIdentity
  have hInnerMassLower :
      κ*m₀/4 ≤ Internal.boundaryTrace C' F.m C'.a0 := by
    have h := hRetainedAtStart
    rw [← hMassIdentity] at h
    exact h

  have hBoundary := hC'.2.2 C'.a0 ⟨le_rfl,hC'.1.le⟩
  have hBoundaryPoint :
      (C'.a0,C'.boundary C'.a0) ∈ (originalTriangle ui).points := hBoundary.1.1
  have hBoundaryCylinder :
      (C'.a0,C'.boundary C'.a0) ∈ Internal.cylinderPoints
        (originalTriangle ui) F C' := by
    exact ⟨hBoundaryPoint,⟨le_rfl,hC'.1.le⟩,hBoundary.2.le⟩
  have hMargin := hGeometry'.1 _ hBoundaryCylinder
  have hMuMass : mu F C'.a0 (C'.boundary C'.a0) =
      2*Internal.boundaryTrace C' F.m C'.a0/C'.radius := by
    rw [mu_eq_mass_ratio_on hSource hBoundaryPoint,hBoundary.2]
    rfl
  have hUpper : 2*Internal.boundaryTrace C' F.m C'.a0/C'.radius ≤ 1-κ := by
    rw [hMuMass] at hMargin
    linarith
  have hLower : epsilonB ≤
      2*Internal.boundaryTrace C' F.m C'.a0/C'.radius := by
    have hBase : κ*m₀/2 ≤ 2*Internal.boundaryTrace C' F.m C'.a0 := by
      nlinarith [hInnerMassLower]
    have hScale : epsilonB*C'.radius = κ*m₀/2 := by
      rw [hRadiusC']
      dsimp [epsilonB,B,A,b,M]
      field_simp [ne_of_gt hA,ne_of_gt (show 0 < ell by linarith)]
      <;> ring
    apply (le_div_iff₀ hC'.2.1).2
    calc
      epsilonB*C'.radius = κ*m₀/2 := hScale
      _ ≤ 2*Internal.boundaryTrace C' F.m C'.a0 := hBase

  have hThresholdDuration :
      Internal.boundaryDuration F C' C'.a0 C'.a1 =
        thresholdObservationDuration (κ/8) K epsilonB*C'.radius := by
    rw [hPrefixDuration,hRadiusC']
  have hThreshold := source_radiusCylinder_threshold_observation
    hSource hC' hGeometry' hκ hK hEpsilonB hLower hUpper
      hThresholdDuration c
  have hSizeEnergy : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C'.radius := by
    calc
      64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) = 64*M := by
        simp only [M,m₀,A]
      _ ≤ b := by
        dsimp [b]
        exact mul_le_mul_of_nonneg_right (by linarith : (64:ℝ) ≤ ell) hM.le
      _ = C'.radius := hRadiusC'.symm
  have hEnergy := source_smallMass_nested_boundary_observation_bound
    hSource hC hGeometry hC' hκ hK c hMass hBudget hdeltaK hDeltaObservation
      hStart hEnd hInnerRadiusUpper hSizeEnergy hLate hRadiusScale hDurationProfile
  have hInnerObs := hThreshold
  change e*C'.radius < Internal.boundaryObservation F C' c C'.a0 C'.a1 at hInnerObs
  rw [hRadiusC'] at hInnerObs
  have hInnerObservationSmall :
      Internal.boundaryObservation F C' c C'.a0 C'.a1 < q*M := by
    have hEobs : E ≤ delta*m₀ := hDeltaObservation
    have hChi : 0 ≤ chi := by
      dsimp [chi,Q,Cin,Cout]
      positivity
    have hCoeffNonneg : 0 ≤ 28+chi*H/ell^2 := by
      exact add_nonneg (by norm_num)
        (div_nonneg (mul_nonneg hChi hH.le) (sq_nonneg ell))
    have hErr1 : (28+chi*H/ell^2)*E < q/4*M := by
      calc
        (28+chi*H/ell^2)*E ≤ (28+chi*H/ell^2)*(delta*m₀) :=
          mul_le_mul_of_nonneg_left hEobs hCoeffNonneg
        _ = ((28+chi*H/ell^2)*delta/A)*M := by
          dsimp [M,m₀]
          field_simp [ne_of_gt hA]
          <;> ring
        _ < (q/4)*M := mul_lt_mul_of_pos_right hDeltaScale hM
    have hErr2 : chi*H*(M/ell^3) < q/4*M := by
      have h := mul_lt_mul_of_pos_right hChiScale hM
      calc
        chi*H*(M/ell^3) = (chi*H/ell^3)*M := by ring
        _ < (q/4)*M := by nlinarith only [h]
    have hEnergyBound :
        Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
          28*E+chi*H*(M/ell^3+E/ell^2) := by
      change Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
        28*E+chi*H*(M/ell^3+E/ell^2) at hEnergy
      exact hEnergy
    have hInnerObsBound :
        Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
          (28+chi*H/ell^2)*E+chi*H*(M/ell^3) := by
      calc
        Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
            28*E+chi*H*(M/ell^3+E/ell^2) := hEnergyBound
        _ = (28+chi*H/ell^2)*E+chi*H*(M/ell^3) := by ring
    have hTotal :
        (28+chi*H/ell^2)*E+chi*H*(M/ell^3) < q/2*M := by
      nlinarith only [hErr1,hErr2]
    have hQhalf : q/2*M < q*M := by
      nlinarith only [hq,hM]
    exact lt_of_le_of_lt hInnerObsBound (lt_trans hTotal hQhalf)
  have hScaleOrder : q*M ≤ e*b := by
    calc
      q*M ≤ (e*ell)*M := mul_le_mul_of_nonneg_right hqScale hM.le
      _ = e*b := by
        dsimp [b]
        ring
  have hBoundByScale :
      Internal.boundaryObservation F C' c C'.a0 C'.a1 < e*b :=
    lt_of_lt_of_le hInnerObservationSmall hScaleOrder
  exact (not_lt_of_ge hBoundByScale.le) hInnerObs

end ExtensionPrinciple.Proofs
