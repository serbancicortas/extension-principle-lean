import ExtensionPrinciple.Proofs.SmallMassRetainedInnerMass
import ExtensionPrinciple.Proofs.SmallMassObservationScale
import ExtensionPrinciple.Proofs.SmallMassObservationSmallness
import ExtensionPrinciple.Proofs.SmallMassChargeBound
import ExtensionPrinciple.Proofs.SmallMassThetaDecomposition
import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingRadialError
import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingDerivativeError
import Mathlib.Tactic

/-! Source-facing P15 parameter selection, latest TeX 1444–1454 and
1505–1535. The logarithmic threshold scale is selected first, then the
retained-mass producer supplies a source-independent base smallness pair,
and the ordinary scalar shrinkage lemma makes the final choices. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Choose all P15 coefficients before the source data and retain the actual
inner chart mass under the resulting small-observation hypotheses. -/
theorem exists_smallMass_observation_parameters
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ ell D epsilon₀ delta : ℝ,
      64 ≤ ell ∧ 0 < D ∧ 0 < epsilon₀ ∧ 0 < delta ∧ delta ≤ 1/(16*K) ∧
      let A := 2+κ⁻¹
      let B := κ/(2*A)
      let deltaB := κ/8
      let c0 := thresholdPreliminaryFluxConstant deltaB
      let epsilonB := B/ell
      let Cepsilon := thresholdObservationDuration deltaB K epsilonB
      let eta := thresholdObservationAmplitude c0 epsilonB Cepsilon
      let e := thresholdObservationScale c0 epsilonB K Cepsilon eta
      let H := 2*Cepsilon
      let q := 1/(D*ell^2*(1+Real.log ell)^2)
      let Q := smallMassAnnulusChargeConstant κ K
      let Cin := smallMassVolterraIncomingDerivativeConstant K
      let Cout := smallMassVolterraOutgoingErrorConstant K
      let chi := 4096*(1+Q^2)*(1+Cin^2+Cout^2)
      0 < epsilonB ∧ epsilonB < 1 ∧ 0 < H ∧ 0 < q ∧
        q ≤ e*ell ∧ chi*H/ell^3 < q/4 ∧
        ell*A*epsilon₀ ≤ 1/2 ∧ H*ell*A*epsilon₀ ≤ 1 ∧
        ((28+chi*H/ell^2)*delta)/A < q/4 ∧
        ∀ {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
          (hSource : Internal.SourceSolution (originalTriangle ui) F)
          (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
          (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
          (c : ℝ)
          (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
          (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1),
          Internal.boundaryTrace C F.m C.a0/C.radius ≤ epsilon₀ →
          Internal.boundaryObservation F C c C.a0 C.a1 ≤
            delta*Internal.boundaryTrace C F.m C.a0 →
          let m₀ := Internal.boundaryTrace C F.m C.a0
          let M := A*m₀
          let b := ell*M
          b < C.radius ∧
            ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
              (K+2)*C.radius ≤ s →
              κ*m₀/4 ≤ radiusCylinderChartMass F C s
                (closedIntervalCoordinateInverse
                  (radiusCylinderChartAxisTime F C s) s
                  (radiusCylinderChartRadius F C s) b) := by
  let A : ℝ := 2+κ⁻¹
  let B : ℝ := κ/(2*A)
  let deltaB : ℝ := κ/8
  let Q : ℝ := smallMassAnnulusChargeConstant κ K
  let Cin : ℝ := smallMassVolterraIncomingDerivativeConstant K
  let Cout : ℝ := smallMassVolterraOutgoingErrorConstant K
  let chi : ℝ := 4096*(1+Q^2)*(1+Cin^2+Cout^2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ : 0 < Q := smallMassAnnulusChargeConstant_pos hκ hK
  have hCin : 0 < Cin := smallMassVolterraIncomingDerivativeConstant_pos hK
  have hCout : 0 < Cout := smallMassVolterraOutgoingErrorConstant_pos hK
  have hChi : 0 ≤ chi := by
    dsimp [chi]
    positivity

  obtain ⟨ell₀, hEll₀, hRetainedChoices⟩ :=
    source_smallMass_retained_inner_chart_mass hκ hK
  obtain ⟨ell, D, hEllCutoff, hD, hScale⟩ :=
    exists_small_mass_observation_scale (ell₀ := ell₀) hκ hK hChi
  have hEll0Le : ell₀ ≤ ell :=
    (le_max_right 64 ell₀).trans hEllCutoff
  obtain ⟨epsilonBase, deltaBase, hEpsilonBase, hDeltaBase,
      hDeltaBaseK, hRetainedAtScale⟩ := hRetainedChoices ell hEll0Le

  let epsilonB : ℝ := B/ell
  let Cepsilon : ℝ := thresholdObservationDuration deltaB K epsilonB
  let eta : ℝ := thresholdObservationAmplitude
    (thresholdPreliminaryFluxConstant deltaB) epsilonB Cepsilon
  let e : ℝ := thresholdObservationScale
    (thresholdPreliminaryFluxConstant deltaB) epsilonB K Cepsilon eta
  let H : ℝ := 2*Cepsilon
  let q : ℝ := 1/(D*ell^2*(1+Real.log ell)^2)
  change 0 < epsilonB ∧ epsilonB < 1 ∧ 0 < H ∧ 0 < q ∧
    q ≤ e*ell ∧ chi*H/ell^3 < q/4 at hScale
  rcases hScale with ⟨hEpsilonB, hEpsilonBOne, hH, hQOrder, hScaleLower,
    hScaleUpper⟩

  obtain ⟨epsilon₀, delta, hEpsilon₀, hDelta, hEpsilonShrink,
      hDeltaShrink, hEpsilonRadius, hEpsilonDuration, hDeltaObservation⟩ :=
    exists_small_mass_observation_smallness hA hH
      (by linarith : 0 < ell) hQOrder hEpsilonBase hDeltaBase hChi

  refine ⟨ell, D, epsilon₀, delta, ?_, hD, hEpsilon₀, hDelta,
    hDeltaShrink.trans hDeltaBaseK, ?_⟩
  · exact (le_max_left 64 ell₀).trans hEllCutoff
  change
    0 < epsilonB ∧ epsilonB < 1 ∧ 0 < H ∧ 0 < q ∧
      q ≤ e*ell ∧ chi*H/ell^3 < q/4 ∧
      ell*A*epsilon₀ ≤ 1/2 ∧ H*ell*A*epsilon₀ ≤ 1 ∧
      ((28+chi*H/ell^2)*delta)/A < q/4 ∧ _
  refine ⟨hEpsilonB,hEpsilonBOne,hH,hQOrder,hScaleLower,hScaleUpper,
    hEpsilonRadius,hEpsilonDuration,hDeltaObservation,?_⟩
  intro ui F C hSource hC hGeometry c hMass hBudget hSmallRatio hObservation
  have hRetained := hRetainedAtScale hSource hC hGeometry c hMass hBudget
    (le_trans hSmallRatio hEpsilonShrink)
    (le_trans hObservation (mul_le_mul_of_nonneg_right hDeltaShrink hMass.le))
  exact hRetained

end ExtensionPrinciple.Proofs
