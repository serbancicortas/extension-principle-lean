import ExtensionPrinciple.Proofs.NestedBoundaryChart
import ExtensionPrinciple.Proofs.CylinderRadialCoordinateCalculus
import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import ExtensionPrinciple.Proofs.CylinderChartDomain
import ExtensionPrinciple.Proofs.SidewaysChartMass

/-! Identify the mass at a smaller cylinder's native boundary with the
actual mass in the one outer chart, latest TeX 824–850 and 1444–1454. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The smaller native boundary mass is the outer-chart mass at its actual
radial-coordinate inverse. -/
theorem radiusCylinder_nested_boundary_mass_chart_identity
    {ui u : ℝ} {F : NullFields} {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hC' : Internal.IsRadiusCylinder (originalTriangle ui) F C')
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
    (hRadius : C'.radius ≤ C.radius)
    (hu : u ∈ Set.Icc C'.a0 C'.a1) :
    Internal.boundaryTrace C' F.m u =
      radiusCylinderChartMass F C (radiusCylinderBoundaryTime F C u)
        (closedIntervalCoordinateInverse
          (radiusCylinderChartAxisTime F C (radiusCylinderBoundaryTime F C u))
          (radiusCylinderBoundaryTime F C u)
          (radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C u))
          C'.radius) := by
  let s : ℝ := radiusCylinderBoundaryTime F C u
  let γ : ℝ := radiusCylinderChartAxisTime F C s
  let row : ℝ → ℝ := radiusCylinderChartRadius F C s
  let t : ℝ := radiusCylinderIncomingTimeExtension F C (C'.boundary u)
  let p : Point := (u, C'.boundary u)
  have huOuter : u ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hu.1, hu.2.trans hEnd⟩
  have hCoordinates := radiusCylinder_coordinate_inverse_properties hSource hC
  have hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    rw [show s = radiusCylinderBoundaryTime F C u by rfl,
      ← hCoordinates.2.1.1]
    exact ⟨u, huOuter, rfl⟩
  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hs
  have hAxisSlice := radiusCylinder_chartAxis_timeSlice hSource hC s hs
  have hInnerBoundary := hC'.2.2 u hu
  have hOuterPoint : p ∈ Internal.cylinderPoints (originalTriangle ui) F C := by
    exact ⟨hInnerBoundary.1.1, huOuter, hInnerBoundary.2.trans_le hRadius⟩
  have hChartBack := (radiusCylinder_chart_bijection hSource hC).1 p hOuterPoint
  have hChartPair : radiusCylinderChartMap F C p = (s,t) := by
    apply Prod.ext
    · rfl
    · rfl
  have hBack : radiusCylinderChartInverse F C (s,t) = p := by
    rw [← hChartPair]
    exact hChartBack.2
  have htSlice : t ∈ radiusCylinderChartTSlice (originalTriangle ui) F C s := by
    change (s,t) ∈ radiusCylinderChartPoints (originalTriangle ui) F C
    rw [← hChartPair]
    exact hChartBack.1
  have htRow : t ∈ Set.Icc γ s := by
    rw [hAxisSlice.2] at htSlice
    simpa only [γ] using htSlice
  have hRowT : row t = C'.radius := by
    change radiusCylinderChartRadius F C s
      (radiusCylinderIncomingTimeExtension F C (C'.boundary u)) = C'.radius
    exact (radiusCylinder_nested_boundary_chart hSource hC hC'
      hStart hEnd hRadius u hu).2.1
  have hInverseProperties := closedIntervalCoordinateInverse_properties
    hRadial.1 hRadial.2.2.2.1 hRadial.2.2.2.2.1
  have hInverseRadius :
      closedIntervalCoordinateInverse γ s row C'.radius = t := by
    calc
      closedIntervalCoordinateInverse γ s row C'.radius =
          closedIntervalCoordinateInverse γ s row (row t) := by rw [hRowT]
      _ = t := hInverseProperties.2.2.1 t htRow
  have hOutInverse : radiusCylinderOutgoingTimeInverse F C s = u :=
    hCoordinates.2.1.2.2.1 u huOuter
  have hInInverse : radiusCylinderIncomingTimeInverse F C t = C'.boundary u := by
    have h := congrArg Prod.snd hBack
    simpa only [radiusCylinderChartInverse] using h
  change F.m u (C'.boundary u) =
    F.m (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C
        (closedIntervalCoordinateInverse γ s row C'.radius))
  rw [hOutInverse, hInverseRadius, hInInverse]

end ExtensionPrinciple.Proofs
