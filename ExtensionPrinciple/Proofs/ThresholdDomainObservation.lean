import ExtensionPrinciple.Proofs.ThresholdOriginalObservation
import ExtensionPrinciple.Proofs.CylinderGeometryNormalization
import ExtensionPrinciple.Proofs.CylinderIntegralTranslation

/-! Internal transport of threshold observation to every TriangleDomain,
latest TeX801–850 and1030–1150. Geometry, source laws, mass trace, duration
and observation are translated by proved identities; the missing future-axis
endpoint is not added to the original punctured domain. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_threshold_observation_any_domain
    {D : TriangleDomain} {κ K ε : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hGeometry : Internal.CylinderGeometry D F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (hε : 0 < ε)
    (hLower : ε ≤ 2*Internal.boundaryTrace C F.m C.a0/C.radius)
    (hUpper : 2*Internal.boundaryTrace C F.m C.a0/C.radius ≤ 1-κ)
    (hDuration : Internal.boundaryDuration F C C.a0 C.a1 =
      thresholdObservationDuration (κ/8) K ε*C.radius) (c : ℝ) :
    let δ := κ/8
    let c0 := thresholdPreliminaryFluxConstant δ
    let A := thresholdObservationDuration δ K ε
    let η := thresholdObservationAmplitude c0 ε A
    let e := thresholdObservationScale c0 ε K A η
    e*C.radius < Internal.boundaryObservation F C c C.a0 C.a1 := by
  dsimp only
  let a := D.endpoint
  let F' := translatedFields a F
  let C' := translatedCylinder a C
  let δ := κ/8
  let c0 := thresholdPreliminaryFluxConstant δ
  let A := thresholdObservationDuration δ K ε
  let η := thresholdObservationAmplitude c0 ε A
  let e := thresholdObservationScale c0 ε K A η
  change e*C.radius < Internal.boundaryObservation F C c C.a0 C.a1
  have hOriginalSource : Internal.SourceSolution (originalTriangle (D.initial-a)) F' :=
    source_solution_original_normalization hSource
  have hOriginalC : Internal.IsRadiusCylinder (originalTriangle (D.initial-a)) F' C' :=
    radiusCylinder_original_normalization hC
  have hOriginalGeometry : Internal.CylinderGeometry (originalTriangle (D.initial-a)) F' C' κ K :=
    cylinderGeometry_original_normalization hGeometry
  have hMass : Internal.boundaryTrace C' F'.m C'.a0 = Internal.boundaryTrace C F.m C.a0 := by
    change Internal.boundaryTrace (translatedCylinder a C) (translatedField a F.m) (C.a0-a) = _
    rw [boundaryTrace_translatedCylinder,sub_add_cancel]
  have hOriginalLower : ε ≤ 2*Internal.boundaryTrace C' F'.m C'.a0/C'.radius := by
    rw [hMass]
    exact hLower
  have hOriginalUpper : 2*Internal.boundaryTrace C' F'.m C'.a0/C'.radius ≤ 1-κ := by
    rw [hMass]
    exact hUpper
  have hDurationTranslation : Internal.boundaryDuration F' C' C'.a0 C'.a1 =
      Internal.boundaryDuration F C C.a0 C.a1 :=
    boundaryDuration_translatedCylinder a F C hC.1.le
  have hOriginalDuration : Internal.boundaryDuration F' C' C'.a0 C'.a1 =
      thresholdObservationDuration (κ/8) K ε*C'.radius := by
    rw [hDurationTranslation]
    exact hDuration
  have hObservationTranslation : Internal.boundaryObservation F' C' c C'.a0 C'.a1 =
      Internal.boundaryObservation F C c C.a0 C.a1 :=
    boundaryObservation_translatedCylinder a F C c hC.1.le
  have hResult := source_radiusCylinder_threshold_observation
    hOriginalSource hOriginalC hOriginalGeometry hκ hK hε
    hOriginalLower hOriginalUpper hOriginalDuration c
  change e*C'.radius < Internal.boundaryObservation F' C' c C'.a0 C'.a1 at hResult
  rw [hObservationTranslation] at hResult
  exact hResult

end ExtensionPrinciple.Proofs
