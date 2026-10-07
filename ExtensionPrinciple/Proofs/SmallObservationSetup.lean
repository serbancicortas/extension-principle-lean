import ExtensionPrinciple.Proofs.SmallObservationInteriorMass
import ExtensionPrinciple.Proofs.SmallObservationPrimitiveBound
import ExtensionPrinciple.Proofs.SmallObservationChargeEstimate

/-! Joint P12 producer, latest TeX1165–1239. The small-observation premise
is conditional cylinder data for the internal contradiction argument. No
estimate here is an additional premise of either frozen root. Weak collar
bounds from TeX1241 onward belong to P13 and are not claimed here. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_small_observation_setup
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
    (radiusCylinderChartShiftedBoundary F C c 0)^2 <
      Internal.boundaryTrace C F.m C.a0*C.radius ∧
    (∀ p ∈ Internal.cylinderPoints (originalTriangle ui) F C,
      0 ≤ F.m p.1 p.2 ∧ F.m p.1 p.2 ≤
        (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ∧
    (∀ u ∈ Set.Icc C.a0 C.a1,
      Internal.boundaryTrace C F.m u ≤ Internal.shiftedBoundaryEnergy F C c u ∧
      Internal.shiftedBoundaryEnergy F C c u ≤
        (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0 ∧
      Internal.boundaryTrace C F.m C.a0 - Internal.boundaryObservation F C c C.a0 C.a1 ≤
        Internal.shiftedBoundaryEnergy F C c u) ∧
    (∀ s ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1),
      0 ≤ radiusCylinderChartAxisTime F C s ∧ radiusCylinderChartAxisTime F C s < s ∧
      HasDerivWithinAt (radiusCylinderBoundaryCoefficient F C c)
        (radiusCylinderBoundaryCoefficientSlope F C c s)
        (Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1)) s) ∧
    (∫ s in K*C.radius..radiusCylinderBoundaryTime F C C.a1,
      (radiusCylinderBoundaryCoefficientSlope F C c s)^2) ≤
      3*(1+K)*Internal.boundaryObservation F C c C.a0 C.a1 ∧
    (∀ s t, (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C →
      K*C.radius ≤ s →
      |∫ σ in radiusCylinderChartAxisTime F C s..t,
        radiusCylinderChartRadialBoundary F C c σ| ≤
      Real.sqrt (K*radiusCylinderChartRadius F C s t*
        Internal.boundaryObservation F C c C.a0 C.a1)) := by
  refine ⟨source_radiusCylinder_small_observation_initial_scalar
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation,
    source_radiusCylinder_small_observation_interior_mass_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation,
    source_radiusCylinder_small_observation_energy_bounds
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation,?_,
    source_radiusCylinder_boundaryCoefficient_square_integral_bound
      hSource hC hGeometry hK c hBudget,?_⟩
  · intro s hs
    have h := (source_radiusCylinder_late_axis_slope_calculus hSource hC hGeometry hK).2 s hs
    exact ⟨h.2.2.2.1,h.2.2.2.2,
      source_radiusCylinder_boundaryCoefficientSlope_is_derivative hSource hC hGeometry hK c hs⟩
  · intro s t hq hLate
    exact source_radiusCylinder_late_boundary_primitive_bound hSource hC hGeometry hK c hq hLate

end ExtensionPrinciple.Proofs
