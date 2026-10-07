import ExtensionPrinciple.Proofs.SmallMassBoundaryScalar
import ExtensionPrinciple.Proofs.SmallObservationEnergyBounds
import ExtensionPrinciple.Proofs.SmallMassInitialEnergyBound
import ExtensionPrinciple.Proofs.SidewaysChartEndpoints

/-! The exact late boundary mass lower bound, latest TeX1436–1443.
The energy lower bound, scalar bound, and logarithmic mass comparison are
derived from the source solution and the previously proved packets. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_late_boundary_mass_lower_bound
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
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let Q := smallMassAnnulusChargeConstant κ K
    κ*(Internal.boundaryTrace C F.m C.a0-(1+K)*E-Q^2*M^2/C.radius) ≤
      radiusCylinderChartMass F C s s := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Q := smallMassAnnulusChargeConstant κ K
  let u := radiusCylinderOutgoingTimeInverse F C s
  change κ*(Internal.boundaryTrace C F.m C.a0-(1+K)*E-Q^2*M^2/C.radius) ≤
    radiusCylinderChartMass F C s s

  have hRadius : 0 < C.radius := hC.2.1
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hu : u ∈ Set.Icc C.a0 C.a1 := hProps.2.1.2.1 s hs
  have hFace := hC.2.2 u hu
  have hBoundaryPoint : (u,C.boundary u) ∈ (originalTriangle ui).points := hFace.1.1
  have hBoundaryRadius : F.r u (C.boundary u) = C.radius := hFace.2
  have hChartBoundary := radiusCylinder_chart_boundary_inverse hSource hC hs
  have hChartMass : radiusCylinderChartMass F C s s =
      Internal.boundaryTrace C F.m u := by
    change F.m u (radiusCylinderIncomingTimeInverse F C s) =
      Internal.boundaryTrace C F.m u
    rw [hChartBoundary]
    rfl

  have hSigns := hSource.2.2.1 (u,C.boundary u) hBoundaryPoint
  have hCylinderPoint : (u,C.boundary u) ∈
      Internal.cylinderPoints (originalTriangle ui) F C :=
    ⟨hBoundaryPoint,hu,hBoundaryRadius.le⟩
  have hLapse := hGeometry.1 (u,C.boundary u) hCylinderPoint
  have hMuMass : mu F u (C.boundary u) =
      2*Internal.boundaryTrace C F.m u/C.radius := by
    rw [mu_eq_mass_ratio_on hSource hBoundaryPoint,hBoundaryRadius]
    rfl
  have hLog := neg_log_one_sub_le_ratio hSigns.2.2.2
  have hLogRatio : -Real.log (1-mu F u (C.boundary u)) ≤
      mu F u (C.boundary u)/κ := by
    calc
      -Real.log (1-mu F u (C.boundary u)) ≤
          mu F u (C.boundary u)/(1-mu F u (C.boundary u)) := hLog
      _ ≤ mu F u (C.boundary u)/κ :=
        div_le_div_of_nonneg_left hSigns.2.2.1 hκ hLapse
  have hLogMass : C.radius/2 *
      (-Real.log (1-mu F u (C.boundary u))) ≤
      Internal.boundaryTrace C F.m u/κ := by
    calc
      C.radius/2 * (-Real.log (1-mu F u (C.boundary u))) ≤
          C.radius/2 * (mu F u (C.boundary u)/κ) :=
        mul_le_mul_of_nonneg_left hLogRatio (by positivity)
      _ = Internal.boundaryTrace C F.m u/κ := by
        rw [hMuMass]
        field_simp [ne_of_gt hRadius,ne_of_gt hκ]
        <;> ring

  have hBoundaryScalar : radiusCylinderChartShiftedBoundary F C c s =
      C.radius*(Internal.boundaryTrace C F.phi u-c) := by
    change Internal.boundaryTrace C (Internal.shiftedScalar F c) u = _
    dsimp [Internal.boundaryTrace,Internal.shiftedScalar]
    rw [hBoundaryRadius]
  have hScalarEnergy :
      (radiusCylinderChartShiftedBoundary F C c s)^2/(2*C.radius) =
        C.radius/2*(Internal.boundaryTrace C F.phi u-c)^2 := by
    rw [hBoundaryScalar]
    field_simp [ne_of_gt hRadius]
    <;> ring
  have hEnergyDifference :
      Internal.shiftedBoundaryEnergy F C c u-
        (radiusCylinderChartShiftedBoundary F C c s)^2/(2*C.radius) =
          C.radius/2*(-Real.log (1-mu F u (C.boundary u))) := by
    dsimp [Internal.shiftedBoundaryEnergy]
    rw [hScalarEnergy]
    dsimp [Internal.boundaryTrace]
    ring
  have hEnergyExcess : Internal.shiftedBoundaryEnergy F C c u-
      (radiusCylinderChartShiftedBoundary F C c s)^2/(2*C.radius) ≤
        Internal.boundaryTrace C F.m u/κ := by
    rw [hEnergyDifference]
    exact hLogMass

  have hEnergyBounds := source_radiusCylinder_small_observation_energy_bounds
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  have hEnergyLower : Internal.boundaryTrace C F.m C.a0-E ≤
      Internal.shiftedBoundaryEnergy F C c u := (hEnergyBounds u hu).2.2
  have hScalarBound :=
    source_radiusCylinder_small_observation_boundary_scalar_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize
  change (radiusCylinderChartShiftedBoundary F C c s)^2/(2*C.radius) ≤
    Q^2*M^2/C.radius+K*E at hScalarBound
  have hCore : Internal.boundaryTrace C F.m C.a0-(1+K)*E-Q^2*M^2/C.radius ≤
      Internal.boundaryTrace C F.m u/κ := by
    linarith only [hEnergyLower,hScalarBound,hEnergyExcess]
  calc
    κ*(Internal.boundaryTrace C F.m C.a0-(1+K)*E-Q^2*M^2/C.radius) ≤
        κ*(Internal.boundaryTrace C F.m u/κ) := mul_le_mul_of_nonneg_left hCore hκ.le
    _ = Internal.boundaryTrace C F.m u := by
      field_simp [ne_of_gt hκ]
    _ = radiusCylinderChartMass F C s s := hChartMass.symm

end ExtensionPrinciple.Proofs
