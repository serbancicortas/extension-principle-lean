import ExtensionPrinciple.Proofs.SmallMassInitialEnergyBound
import ExtensionPrinciple.Proofs.CylinderChartNormalization
import ExtensionPrinciple.Proofs.BoundaryEnergyPositivity
import ExtensionPrinciple.Proofs.BoundaryObservationDerivatives
import ExtensionPrinciple.Proofs.ReducedIdentities
import Mathlib.Tactic

/-! Initial shifted-energy bounds for the P16 argument, latest TeX 1558–1563.
All lapse and mass comparisons are derived at the actual initial cylinder
boundary from the source signs and the cylinder geometry. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The initial shifted energy is bounded by its scalar-square contribution
and the source mass term. The two conditional estimates use that bound on
the corresponding side of the scalar/mass split. -/
theorem source_radiusCylinder_initial_shifted_energy_bounds
    {ui κ K : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ) :
    let m0 := Internal.boundaryTrace C F.m C.a0
    let E0 := Internal.shiftedBoundaryEnergy F C c C.a0
    let X := C.radius*(Internal.boundaryTrace C F.phi C.a0-c)^2
    let D0 := 1/2+κ⁻¹
    0 ≤ m0 ∧ 0 ≤ E0 ∧ E0 ≤ X/2+m0/κ ∧
      X = (radiusCylinderChartShiftedBoundary F C c 0)^2/C.radius ∧
      (X ≤ m0 → E0 ≤ D0*m0) ∧ (m0 < X → E0 ≤ D0*X) := by
  let m0 : ℝ := Internal.boundaryTrace C F.m C.a0
  let E0 : ℝ := Internal.shiftedBoundaryEnergy F C c C.a0
  let p : ℝ := Internal.boundaryTrace C F.phi C.a0-c
  let X : ℝ := C.radius*p^2
  let D0 : ℝ := 1/2+κ⁻¹

  have hRadius : 0 < C.radius := hC.2.1
  have hFace := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hSigns := hSource.2.2.1 _ hFace.1.1
  have hMuNonneg : 0 ≤ mu F C.a0 (C.boundary C.a0) := hSigns.2.2.1
  have hMuLt : mu F C.a0 (C.boundary C.a0) < 1 := hSigns.2.2.2
  have hMuMass : mu F C.a0 (C.boundary C.a0) = 2*m0/C.radius := by
    rw [mu_eq_mass_ratio_on hSource hFace.1.1,hFace.2]
    rfl
  have hMuTrace : Internal.boundaryTrace C (mu F) C.a0 = 2*m0/C.radius := by
    change mu F C.a0 (C.boundary C.a0) = 2*m0/C.radius
    exact hMuMass

  have hMassNonneg : 0 ≤ m0 := by
    have hFactor : 0 < (2:ℝ)/C.radius := by positivity
    have hScaled : 0 ≤ ((2:ℝ)/C.radius)*m0 := by
      calc
        ((2:ℝ)/C.radius)*m0 = 2*m0/C.radius := by ring
        _ = mu F C.a0 (C.boundary C.a0) := hMuMass.symm
        _ ≥ 0 := hMuNonneg
    exact (mul_nonneg_iff_of_pos_left hFactor).mp hScaled

  have hCylinderPoint :
      (C.a0,C.boundary C.a0) ∈ Internal.cylinderPoints
        (originalTriangle ui) F C := by
    exact ⟨hFace.1.1,⟨le_rfl,hC.1.le⟩,hFace.2.le⟩
  have hMargin : κ ≤ 1-mu F C.a0 (C.boundary C.a0) :=
    hGeometry.1 _ hCylinderPoint
  have hLapse : κ ≤ 1-2*m0/C.radius := by
    rw [← hMuMass]
    exact hMargin
  have hRatio : 2*m0/C.radius < 1 := by
    rw [← hMuMass]
    exact hMuLt
  have hMuRatioNonneg : 0 ≤ 2*m0/C.radius := by
    rw [← hMuMass]
    exact hMuNonneg

  have hLogUpper : -Real.log (1-2*m0/C.radius) ≤ (2*m0/C.radius)/κ := by
    exact (neg_log_one_sub_le_ratio hRatio).trans
      (div_le_div_of_nonneg_left hMuRatioNonneg hκ hLapse)
  have hInverse : radiusCylinderOutgoingTimeInverse F C 0 = C.a0 := by
    have h := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.2.1
      C.a0 ⟨le_rfl,hC.1.le⟩
    simpa only [(radiusCylinder_chart_boundary_normalization hSource hC).1] using h
  have hShiftedBoundary :
      radiusCylinderChartShiftedBoundary F C c 0 = C.radius*p := by
    dsimp [radiusCylinderChartShiftedBoundary,Internal.boundaryTrace,
      Internal.shiftedScalar,p]
    rw [hInverse,hFace.2]

  have hChartSquare : X =
      (radiusCylinderChartShiftedBoundary F C c 0)^2/C.radius := by
    rw [hShiftedBoundary]
    dsimp [X]
    field_simp [ne_of_gt hRadius]
    <;> ring

  have hLogScale :
      C.radius/2*((2*m0/C.radius)/κ) = m0/κ := by
    field_simp [ne_of_gt hRadius,ne_of_gt hκ]
    <;> ring
  have hEnergyUpper : E0 ≤ X/2+m0/κ := by
    have hLogTerm := mul_le_mul_of_nonneg_left hLogUpper
      (div_nonneg hRadius.le (by norm_num : (0:ℝ) ≤ 2))
    rw [hLogScale] at hLogTerm
    calc
      E0 = C.radius/2*(p^2 + (-Real.log (1-2*m0/C.radius))) := by
        dsimp [E0,Internal.shiftedBoundaryEnergy,p]
        rw [hMuTrace]
        ring
      _ = C.radius/2*p^2 +
            C.radius/2*(-Real.log (1-2*m0/C.radius)) := by ring
      _ ≤ X/2+m0/κ := by
        have hScalar : C.radius/2*p^2 = X/2 := by
          dsimp [X]
          ring
        rw [hScalar]
        exact add_le_add le_rfl hLogTerm

  have hEnergyLower := (radiusCylinder_boundaryEnergy_lower_bounds hSource hC c
    ⟨le_rfl,hC.1.le⟩).1
  have hEnergyNonneg : 0 ≤ E0 := by
    dsimp [E0]
    exact le_trans hMassNonneg hEnergyLower

  have hSmallBound : X ≤ m0 → E0 ≤ D0*m0 := by
    intro hX
    have hHalf : X/2 ≤ m0/2 := by linarith
    have hInvM : m0/κ = κ⁻¹*m0 := by ring
    rw [hInvM] at hEnergyUpper
    dsimp [D0]
    linarith only [hHalf,hEnergyUpper]
  have hLargeBound : m0 < X → E0 ≤ D0*X := by
    intro hX
    have hInv : m0/κ ≤ X/κ := div_le_div_of_nonneg_right hX.le hκ.le
    have hInvM : m0/κ = κ⁻¹*m0 := by ring
    have hInvX : X/κ = κ⁻¹*X := by ring
    rw [hInvM] at hEnergyUpper
    rw [hInvM,hInvX] at hInv
    dsimp [D0]
    linarith only [hEnergyUpper,hInv]

  refine ⟨hMassNonneg,hEnergyNonneg,hEnergyUpper,hChartSquare,hSmallBound,hLargeBound⟩

end ExtensionPrinciple.Proofs
