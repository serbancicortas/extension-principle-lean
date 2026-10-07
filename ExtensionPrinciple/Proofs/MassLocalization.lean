import ExtensionPrinciple.Proofs.SmallMassChargeBound
import ExtensionPrinciple.Proofs.CylinderHardyPrimitive
import ExtensionPrinciple.Proofs.SmallMassAnnulusPrimitiveEnergy
import ExtensionPrinciple.Proofs.SmallMassRetainedInnerMass
import ExtensionPrinciple.Proofs.SmallMassOuterLocalization
import ExtensionPrinciple.Proofs.SmallMassNestedBoundaryEnergy
import Mathlib.Tactic

/-! The source-facing P14 localization package, latest TeX 1376–1489.
This file only assembles accepted source estimates. Its scale and smallness
parameters are chosen before the source data; the actual row inverse,
smaller-cylinder observation, and duration profile remain explicit. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- P14 source estimates at the actual current row, together with the
observation bound for any certified smaller cylinder at radius `ell*M`.
All coefficient and smallness choices depend only on `κ,K`. -/
theorem source_smallMass_P14_localization
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ ell₀ : ℝ, 64 ≤ ell₀ ∧
      ∀ ell : ℝ, ell₀ ≤ ell →
        ∃ ε₀ δ : ℝ, 0 < ε₀ ∧ 0 < δ ∧ δ ≤ 1/(16*K) ∧
          ∀ {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
            (hSource : Internal.SourceSolution (originalTriangle ui) F)
            (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
            (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
            (c : ℝ)
            (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
            (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
            (hSmallRatio : Internal.boundaryTrace C F.m C.a0/C.radius ≤ ε₀)
            (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
              δ*Internal.boundaryTrace C F.m C.a0),
            let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
            let E := Internal.boundaryObservation F C c C.a0 C.a1
            let b := ell*M
            let γ := radiusCylinderChartAxisTime F C
            let row := radiusCylinderChartRadius F C
            let inv := fun s => closedIntervalCoordinateInverse (γ s) s (row s)
            let Q := smallMassAnnulusChargeConstant κ K
            let CκK := smallMassOuterLocalizationConstant κ K
            b < C.radius ∧
              (∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
                (K+2)*C.radius ≤ s →
                  (M ≥ κ*(radiusCylinderBoundaryCoefficient F C c s)^2/(8*(32*M))-
                      smallMassAnnulusNoiseConstant κ K*E ∧
                    |radiusCylinderBoundaryCoefficient F C c s| ≤ Q*M) ∧
                  (∫ R in b..C.radius,
                    ((fun t => ∫ σ in γ s..t,
                      radiusCylinderChartRadialBoundary F C c σ) (inv s R)/R)^2) ≤
                    4*K^2*E ∧
                  κ*Internal.boundaryTrace C F.m C.a0/4 ≤
                    radiusCylinderChartMass F C s (inv s b) ∧
                  (radiusCylinderChartMass F C s s-
                      radiusCylinderChartMass F C s (inv s b) ≤
                    CκK*(M/ell+E) ∧
                    κ*(Internal.boundaryTrace C F.m C.a0-
                      CκK*(E+M^2/C.radius)) ≤ radiusCylinderChartMass F C s s)) ∧
              (∀ {C' : Internal.RadiusCylinder}
                (hC' : Internal.IsRadiusCylinder (originalTriangle ui) F C')
                (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
                (hRadius : C'.radius ≤ C.radius)
                (hRadiusScale : C'.radius = ell*M)
                (H : ℝ)
                (hDurationProfile :
                  radiusCylinderBoundaryTime F C C'.a1 -
                    radiusCylinderBoundaryTime F C C'.a0 ≤ H*C'.radius)
                (hLateInner : (K+2)*C.radius ≤
                  radiusCylinderBoundaryTime F C C'.a0),
                Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
                28*E+
                    (4096*(1+Q^2)*
                      (1+(smallMassVolterraIncomingDerivativeConstant K)^2+
                        (smallMassVolterraOutgoingErrorConstant K)^2))*
                      H*(M/ell^3+E/ell^2)) := by
  obtain ⟨ell₀,hEll0Bound,hChoose⟩ :=
    source_smallMass_retained_inner_chart_mass hκ hK
  refine ⟨ell₀,hEll0Bound,?_⟩
  intro ell hEll0ToEll
  obtain ⟨ε₀,δ,hε₀,hδ,hδK,hForSource⟩ := hChoose ell hEll0ToEll
  refine ⟨ε₀,δ,hε₀,hδ,hδK,?_⟩
  intro ui F C hSource hC hGeometry c hMass hBudget hSmallRatio hObservation
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let b := ell*M
  let γ := radiusCylinderChartAxisTime F C
  let row := radiusCylinderChartRadius F C
  let inv := fun s => closedIntervalCoordinateInverse (γ s) s (row s)
  let Q := smallMassAnnulusChargeConstant κ K
  let CκK := smallMassOuterLocalizationConstant κ K

  have hSelected := hForSource hSource hC hGeometry c hMass hBudget
    hSmallRatio hObservation
  change b < C.radius ∧
    ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
      (K+2)*C.radius ≤ s →
        κ*Internal.boundaryTrace C F.m C.a0/4 ≤
          radiusCylinderChartMass F C s (inv s b) at hSelected
  rcases hSelected with ⟨hBStrict,hRetained⟩

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hEll : 64 ≤ ell := hEll0Bound.trans hEll0ToEll
  have hEllRadius : ell*M ≤ C.radius := hBStrict.le
  have hSize : 64*M ≤ C.radius := by
    calc
      64*M ≤ ell*M := mul_le_mul_of_nonneg_right hEll hM.le
      _ ≤ C.radius := hEllRadius

  refine ⟨hBStrict,?_ ,?_⟩
  · intro s hs hLate
    have hLateHardy : K*C.radius ≤ s := by
      calc
        K*C.radius ≤ (K+2)*C.radius :=
          mul_le_mul_of_nonneg_right (by linarith) hC.2.1.le
        _ ≤ s := hLate
    have hCharge := source_radiusCylinder_small_observation_annulus_charge_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδK hObservation hs hLate hSize
    have hHardy := source_radiusCylinder_late_primitive_hardy
      hSource hC hGeometry hK c hs hLateHardy (mul_pos (by linarith) hM)
        hEllRadius
    have hOuter := source_radiusCylinder_small_observation_outer_localization
      hSource hC hGeometry hκ hK c hMass hBudget hδK hObservation hs hLate
        hEll hEllRadius
    have hRetainedAtS := hRetained s hs hLate
    change
      (M ≥ κ*(radiusCylinderBoundaryCoefficient F C c s)^2/(8*(32*M))-
          smallMassAnnulusNoiseConstant κ K*E ∧
        |radiusCylinderBoundaryCoefficient F C c s| ≤ Q*M) at hCharge
    change
      (∫ R in b..C.radius,
        ((fun t => ∫ σ in γ s..t, radiusCylinderChartRadialBoundary F C c σ)
          (inv s R)/R)^2) ≤ 4*K^2*E at hHardy
    change
      (radiusCylinderChartMass F C s s-radiusCylinderChartMass F C s (inv s b) ≤
          CκK*(M/ell+E) ∧
        κ*(Internal.boundaryTrace C F.m C.a0-CκK*(E+M^2/C.radius)) ≤
          radiusCylinderChartMass F C s s) at hOuter
    exact ⟨hCharge,hHardy,hRetainedAtS,hOuter⟩
  · intro C' hC' hStart hEnd hRadius hRadiusScale H hDurationProfile hLateInner
    have hSizeInner : 64*M ≤ C'.radius := by
      calc
        64*M ≤ ell*M := mul_le_mul_of_nonneg_right hEll hM.le
        _ = C'.radius := hRadiusScale.symm
    have hNested := source_smallMass_nested_boundary_observation_bound
      hSource hC hGeometry hC' hκ hK c hMass hBudget hδK hObservation
      hStart hEnd hRadius hSizeInner hLateInner hRadiusScale hDurationProfile
    change Internal.boundaryObservation F C' c C'.a0 C'.a1 ≤
      28*E+
        (4096*(1+Q^2)*
          (1+(smallMassVolterraIncomingDerivativeConstant K)^2+
            (smallMassVolterraOutgoingErrorConstant K)^2))*H*(M/ell^3+E/ell^2)
      at hNested
    exact hNested

end ExtensionPrinciple.Proofs
