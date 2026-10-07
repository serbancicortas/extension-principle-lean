import ExtensionPrinciple.Proofs.CylinderChartAxis
import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport

/-! Transport a proved P03 arrival statement into the single outer chart.
Source: latest TeX 859–891. The smaller-cylinder arrival estimate is consumed
from `CylinderGeometry`; the chart only transports its endpoint and duration. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- An inner-cylinder arrival gives an axis point in the outer chart, with
the same boundary-duration bound expressed using the outer-time density. -/
theorem radiusCylinder_nestedArrival_in_outerChart
    {D : TriangleDomain} {F : NullFields}
    {C C' : Internal.RadiusCylinder} {κ K u0 : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hGeometry : Internal.CylinderGeometry D F C κ K)
    (hStart : C.a0 ≤ C'.a0)
    (hEnd : C'.a1 ≤ C.a1)
    (hRadius : C'.radius ≤ C.radius)
    (hu0 : u0 ∈ Set.Icc C'.a0 C'.a1)
    (hBudget : K * C'.radius ≤ Internal.boundaryDuration F C' u0 C'.a1) :
    radiusCylinderBoundaryTime F C (C'.boundary u0) ∈
        Set.Icc (radiusCylinderBoundaryTime F C u0)
          (radiusCylinderBoundaryTime F C C'.a1) ∧
      radiusCylinderChartRadius F C
          (radiusCylinderBoundaryTime F C (C'.boundary u0))
          (radiusCylinderIncomingTimeExtension F C (C'.boundary u0)) = 0 ∧
      (∫ s in radiusCylinderBoundaryTime F C u0..
          radiusCylinderBoundaryTime F C (C'.boundary u0),
        nestedBoundaryDurationDensity F C C' s) ≤ K * C'.radius := by
  have hRay := hGeometry.2 C' hC' hStart hEnd hRadius
  have hArrival := hRay.2 u0 hu0 hBudget
  have hvInner : C'.boundary u0 ∈ Set.Icc u0 C'.a1 := hArrival.1
  have hTimeCalc := radiusCylinder_boundaryTime_calculus hSource hC
  have huOuter : u0 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hu0.1, hu0.2.trans hEnd⟩
  have hvOuter : C'.boundary u0 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans (hu0.1.trans hvInner.1), hvInner.2.trans hEnd⟩
  have hvNested : C'.boundary u0 ∈ Set.Icc C'.a0 C'.a1 :=
    ⟨hu0.1.trans hvInner.1, hvInner.2⟩
  have hEndOuter : C'.a1 ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hC'.1.le, hEnd⟩
  have hOuterTimeBounds :
      radiusCylinderBoundaryTime F C (C'.boundary u0) ∈
        Set.Icc (radiusCylinderBoundaryTime F C u0)
          (radiusCylinderBoundaryTime F C C'.a1) := by
    refine ⟨?_, ?_⟩
    · exact hTimeCalc.2.2.monotoneOn huOuter hvOuter hvInner.1
    · exact hTimeCalc.2.2.monotoneOn hvOuter hEndOuter hvInner.2
  have hCoordinates := radiusCylinder_coordinate_inverse_properties hSource hC
  have hAxisTimeMem : radiusCylinderBoundaryTime F C (C'.boundary u0) ∈
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    rw [← hCoordinates.2.1.1]
    exact ⟨C'.boundary u0, hvOuter, rfl⟩
  have hOutgoingInverse := hCoordinates.2.1.2.2.1 (C'.boundary u0) hvOuter
  have hAxisFacts :=
    (radiusCylinder_chartAxis_properties hSource hC).2
      (radiusCylinderBoundaryTime F C (C'.boundary u0)) hAxisTimeMem
  have hRadiusZero :
      radiusCylinderChartRadius F C
        (radiusCylinderBoundaryTime F C (C'.boundary u0))
        (radiusCylinderIncomingTimeExtension F C (C'.boundary u0)) = 0 := by
    simpa [radiusCylinderChartAxisTime, hOutgoingInverse] using hAxisFacts.2.1
  have hNested := (radiusCylinder_nestedBoundary_integrals hSource hC hC'
    hStart hEnd 0 hu0 hvNested hvInner.1).1
  have hDurationIntegral :
      (∫ s in radiusCylinderBoundaryTime F C u0..
        radiusCylinderBoundaryTime F C (C'.boundary u0),
        nestedBoundaryDurationDensity F C C' s) =
          Internal.boundaryDuration F C' u0 (C'.boundary u0) := hNested
  refine ⟨hOuterTimeBounds, hRadiusZero, ?_⟩
  rw [hDurationIntegral]
  exact hArrival.2

end ExtensionPrinciple.Proofs
