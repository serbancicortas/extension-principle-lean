import ExtensionPrinciple.Proofs.SmallObservationInitialScalar
import ExtensionPrinciple.Proofs.SmallMassInitialEnergyBound
import ExtensionPrinciple.Proofs.BoundaryEnergyPositivity

/-! The actual cylinder initial energy upper bound, latest TeX1184–1189.
The small scalar square is proved by P12a; geometry and source signs
supply every hypothesis of the ordinary logarithm comparison. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_initial_energy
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
    Internal.shiftedBoundaryEnergy F C c C.a0 ≤
      (1/2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0 := by
  have hInitial := source_radiusCylinder_small_observation_initial_scalar
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  have hFace := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hInverse : radiusCylinderOutgoingTimeInverse F C 0 = C.a0 := by
    have h := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.2.1
      C.a0 ⟨le_rfl,hC.1.le⟩
    simpa only [(radiusCylinder_chart_boundary_normalization hSource hC).1] using h
  have hMassRatio : mu F C.a0 (C.boundary C.a0) =
      2*Internal.boundaryTrace C F.m C.a0/C.radius := by
    rw [mu_eq_mass_ratio_on hSource hFace.1.1,hFace.2]
    rfl
  have hLapse : κ ≤ 1-2*Internal.boundaryTrace C F.m C.a0/C.radius := by
    rw [← hMassRatio]
    exact hGeometry.1 _ ⟨hFace.1.1,⟨le_rfl,hC.1.le⟩,hFace.2.le⟩
  have hRatio : 2*Internal.boundaryTrace C F.m C.a0/C.radius < 1 := by
    rw [← hMassRatio]
    exact (hSource.2.2.1 _ hFace.1.1).2.2.2
  have hSquare : (C.radius*(Internal.boundaryTrace C F.phi C.a0-c))^2 ≤
      Internal.boundaryTrace C F.m C.a0*C.radius := by
    dsimp [radiusCylinderChartShiftedBoundary] at hInitial
    rw [hInverse] at hInitial
    simpa only [Internal.boundaryTrace,Internal.shiftedScalar,hFace.2] using hInitial.le
  have hBound := small_mass_initial_energy_upper hC.2.1 hMass.le hκ hLapse hRatio hSquare
  simpa only [Internal.shiftedBoundaryEnergy,Internal.boundaryTrace,hMassRatio] using hBound

end ExtensionPrinciple.Proofs
