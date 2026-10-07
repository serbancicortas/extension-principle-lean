import ExtensionPrinciple.Proofs.SmallObservationInitialEnergy
import ExtensionPrinciple.Proofs.SmallObservationEnergyControl

/-! Source small-observation energy envelope, latest TeX1184–1197.
All energy estimates follow from the actual balance, source positivity and
P12a; the temporary local observation inequality is not a root premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_energy_bounds
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0) :
    ∀ u ∈ Set.Icc C.a0 C.a1,
      Internal.boundaryTrace C F.m u ≤ Internal.shiftedBoundaryEnergy F C c u ∧
      Internal.shiftedBoundaryEnergy F C c u ≤
        (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0 ∧
      Internal.boundaryTrace C F.m C.a0 - Internal.boundaryObservation F C c C.a0 C.a1 ≤
        Internal.shiftedBoundaryEnergy F C c u := by
  have hInitial := source_radiusCylinder_small_observation_initial_energy
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  have hInitialLower := (radiusCylinder_boundaryEnergy_lower_bounds hSource hC c
    (u := C.a0) ⟨le_rfl,hC.1.le⟩).1
  have hδOne : δ ≤ 1 := by
    apply hδ.trans
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<16) (zero_lt_one.trans_le hK))).2
    nlinarith only [hK]
  have hSmall : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      Internal.boundaryTrace C F.m C.a0 :=
    hObservation.trans ((mul_le_mul_of_nonneg_right hδOne hMass.le).trans_eq (one_mul _))
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hZero : radiusCylinderOutgoingTimeInverse F C 0 = C.a0 := by
    have h := hProps.2.1.2.2.1 C.a0 ⟨le_rfl,hC.1.le⟩
    simpa only [(radiusCylinder_chart_boundary_normalization hSource hC).1] using h
  intro u hu
  have hTime : radiusCylinderBoundaryTime F C u ∈
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    rw [← hProps.2.1.1]
    exact ⟨u,hu,rfl⟩
  have hChange := source_radiusCylinder_energy_change_le_observation hSource hC c hTime
  rw [hProps.2.1.2.2.1 u hu,hZero] at hChange
  have hBoth := abs_le.mp hChange
  refine ⟨(radiusCylinder_boundaryEnergy_lower_bounds hSource hC c hu).1,?_,?_⟩
  · nlinarith only [hBoth.2,hInitial,hSmall,hMass.le]
  · linarith only [hBoth.1,hInitialLower]

end ExtensionPrinciple.Proofs
