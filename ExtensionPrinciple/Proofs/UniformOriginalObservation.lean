import ExtensionPrinciple.Internal.UniformObservation
import ExtensionPrinciple.Proofs.SmallMassObservationContradiction
import ExtensionPrinciple.Proofs.LargeMassRatioObservation
import ExtensionPrinciple.Proofs.CylinderSourceNormalization
import ExtensionPrinciple.Proofs.CylinderGeometryNormalization
import ExtensionPrinciple.Proofs.CylinderIntegralTranslation
import ExtensionPrinciple.Proofs.ThresholdObservationConstants
import ExtensionPrinciple.Proofs.ThresholdPreliminaryFlux
import Mathlib.Tactic

/-! Original-domain P15 closure, latest TeX 1539–1543. Constants are fixed
before the source data. The two mass-ratio branches use the proved small-mass
contradiction and the actual duration-matched threshold prefix, respectively;
arbitrary triangle domains are handled by the proved endpoint translation. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The original-domain source results imply the frozen uniform mass
observation proposition on every triangle domain. -/
theorem uniformMassObservation_proved : Internal.uniformMassObservation := by
  intro κ K hκ hK

  obtain ⟨epsilon₀,deltaSmall,hEpsilon₀,hDeltaSmall,hDeltaSmallK,hSmallBranch⟩ :=
    source_smallMass_observation_contradiction hκ hK
  let deltaB : ℝ := κ/8
  let c0 : ℝ := thresholdPreliminaryFluxConstant deltaB
  let epsilon : ℝ := 2*epsilon₀
  let Cepsilon : ℝ := thresholdObservationDuration deltaB K epsilon
  let eta : ℝ := thresholdObservationAmplitude c0 epsilon Cepsilon
  let e : ℝ := thresholdObservationScale c0 epsilon K Cepsilon eta
  let Cobs : ℝ := max (K+4) Cepsilon
  let deltaM : ℝ := min deltaSmall (2*e)

  have hDeltaB : 0 < deltaB := by dsimp [deltaB]; positivity
  have hC0 : 0 < c0 := by
    dsimp [c0]
    exact (threshold_preliminary_flux_constant_bounds hDeltaB).1
  have hEpsilon : 0 < epsilon := by dsimp [epsilon]; positivity
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hThreshold :=
    thresholdObservationConstants_properties hDeltaB hC0 hK hEpsilon
  rcases hThreshold with
    ⟨_,hCepsilonPos,_,_,_,hEtaPos,_,hEPos,_,_,_⟩
  have hCobsPos : 0 < Cobs := by
    dsimp [Cobs]
    exact lt_of_lt_of_le (by linarith : 0 < K+4) (le_max_left _ _)
  have hDeltaMPos : 0 < deltaM := by
    dsimp [deltaM]
    exact lt_min hDeltaSmall (mul_pos (by norm_num) hEPos)
  have hDeltaSmallBound : deltaM ≤ deltaSmall := min_le_left _ _
  have hDeltaLargeBound : deltaM ≤ 2*e := min_le_right _ _

  refine ⟨Cobs,deltaM,hCobsPos,hDeltaMPos,?_⟩
  intro D F C hSource hC hGeometry hMass hDuration c
  let a : ℝ := D.endpoint
  let F' : NullFields := translatedFields a F
  let C' : Internal.RadiusCylinder := translatedCylinder a C
  have hSource' :
      Internal.SourceSolution (originalTriangle (D.initial-D.endpoint)) F' :=
    source_solution_original_normalization hSource
  have hC' :
      Internal.IsRadiusCylinder (originalTriangle (D.initial-D.endpoint)) F' C' :=
    radiusCylinder_original_normalization hC
  have hGeometry' :
      Internal.CylinderGeometry (originalTriangle (D.initial-D.endpoint)) F' C' κ K :=
    cylinderGeometry_original_normalization hGeometry
  have hMassTranslation :
      Internal.boundaryTrace C' F'.m C'.a0 =
        Internal.boundaryTrace C F.m C.a0 := by
    change Internal.boundaryTrace (translatedCylinder a C)
      (translatedField a F.m) (C.a0-a) = _
    rw [boundaryTrace_translatedCylinder,sub_add_cancel]
  have hDurationTranslation :
      Internal.boundaryDuration F' C' C'.a0 C'.a1 =
        Internal.boundaryDuration F C C.a0 C.a1 :=
    boundaryDuration_translatedCylinder a F C hC.1.le
  have hObservationTranslation :
      Internal.boundaryObservation F' C' c C'.a0 C'.a1 =
        Internal.boundaryObservation F C c C.a0 C.a1 :=
    boundaryObservation_translatedCylinder a F C c hC.1.le
  have hMass' : 0 < Internal.boundaryTrace C' F'.m C'.a0 := by
    rw [hMassTranslation]
    exact hMass
  have hDuration' :
      Internal.boundaryDuration F' C' C'.a0 C'.a1 = Cobs*C'.radius := by
    calc
      Internal.boundaryDuration F' C' C'.a0 C'.a1 =
          Internal.boundaryDuration F C C.a0 C.a1 := hDurationTranslation
      _ = Cobs*C.radius := hDuration
      _ = Cobs*C'.radius := by rfl

  let m₀ : ℝ := Internal.boundaryTrace C F.m C.a0
  by_cases hSmall : m₀/C.radius ≤ epsilon₀
  · have hLong' :
        (K+4)*C'.radius ≤ Internal.boundaryDuration F' C' C'.a0 C'.a1 := by
      calc
        (K+4)*C'.radius ≤ Cobs*C'.radius :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hC'.2.1.le
        _ = Internal.boundaryDuration F' C' C'.a0 C'.a1 := hDuration'.symm
    have hRatio' :
        Internal.boundaryTrace C' F'.m C'.a0/C'.radius ≤ epsilon₀ := by
      change Internal.boundaryTrace C' F'.m C'.a0/C.radius ≤ epsilon₀
      rw [hMassTranslation]
      simpa only [m₀] using hSmall
    have hSmallObservation' := hSmallBranch hSource' hC' hGeometry' c hMass' hLong' hRatio'
    have hSmallObservation :
        deltaSmall*m₀ < Internal.boundaryObservation F C c C.a0 C.a1 := by
      calc
        deltaSmall*m₀ =
            deltaSmall*Internal.boundaryTrace C' F'.m C'.a0 := by
          rw [hMassTranslation]
        _ < Internal.boundaryObservation F' C' c C'.a0 C'.a1 := hSmallObservation'
        _ = Internal.boundaryObservation F C c C.a0 C.a1 := hObservationTranslation
    have hScale : deltaM*m₀ ≤ deltaSmall*m₀ :=
      mul_le_mul_of_nonneg_right hDeltaSmallBound hMass.le
    exact lt_of_le_of_lt hScale hSmallObservation
  · have hRatioLarge : epsilon₀ ≤ m₀/C.radius :=
      le_of_lt (lt_of_not_ge hSmall)
    have hRatioLarge' :
        epsilon₀ ≤ Internal.boundaryTrace C' F'.m C'.a0/C'.radius := by
      change epsilon₀ ≤ Internal.boundaryTrace C' F'.m C'.a0/C.radius
      rw [hMassTranslation]
      exact hRatioLarge
    have hThresholdDuration :
        thresholdObservationDuration (κ/8) K (2*epsilon₀)*C'.radius ≤
          Internal.boundaryDuration F' C' C'.a0 C'.a1 := by
      calc
        thresholdObservationDuration (κ/8) K (2*epsilon₀)*C'.radius =
            Cepsilon*C'.radius := by rfl
        _ ≤ Cobs*C'.radius :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hC'.2.1.le
        _ = Internal.boundaryDuration F' C' C'.a0 C'.a1 := hDuration'.symm
    have hLargeObservation' :=
      source_radiusCylinder_large_mass_ratio_observation
        hSource' hC' hGeometry' hκ hK hEpsilon₀ c hMass' hRatioLarge'
        hThresholdDuration
    have hLargeObservation :
        2*e*m₀ < Internal.boundaryObservation F C c C.a0 C.a1 := by
      simpa only [m₀,hMassTranslation,hObservationTranslation] using hLargeObservation'
    have hScale : deltaM*m₀ ≤ 2*e*m₀ :=
      mul_le_mul_of_nonneg_right hDeltaLargeBound hMass.le
    exact lt_of_le_of_lt hScale hLargeObservation

end ExtensionPrinciple.Proofs
