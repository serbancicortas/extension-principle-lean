import ExtensionPrinciple.Proofs.SidewaysChartMass
import ExtensionPrinciple.Proofs.SidewaysChartBoundary

/-! Identification of actual chart endpoints with source boundary labels,
latest TeX824–850 and the mass calculation1143–1148. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem radiusCylinder_chart_boundary_inverse
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    radiusCylinderIncomingTimeInverse F C s =
      C.boundary (radiusCylinderOutgoingTimeInverse F C s) := by
  let u := radiusCylinderOutgoingTimeInverse F C s
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hu : u ∈ Set.Icc C.a0 C.a1 := hProps.2.1.2.1 s hs
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hTime : radiusCylinderBoundaryTime F C u = s := hProps.2.1.2.2.2 s hs
  have hBTime : radiusCylinderIncomingTimeExtension F C (C.boundary u) = s :=
    ((hNorm.2.2 u hu).1).trans hTime
  have hP : (u,C.boundary u) ∈ Internal.cylinderPoints (originalTriangle ui) F C :=
    ⟨(hC.2.2 u hu).1.1,hu,(hC.2.2 u hu).2.le⟩
  have hMatch : radiusCylinderChartMap F C (u,C.boundary u) = (s,s) :=
    Prod.ext hTime hBTime
  have hForward := (radiusCylinder_chart_bijection hSource hC).1 _ hP
  rw [hMatch] at hForward
  exact congrArg Prod.snd hForward.2

theorem source_radiusCylinder_stopped_chart_endpoints
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C U) 0 =
        F.r U (C.boundary C.a0) ∧
      radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C U)
        (radiusCylinderBoundaryTime F C U) = C.radius ∧
      radiusCylinderChartMass F C (radiusCylinderBoundaryTime F C U)
        (radiusCylinderBoundaryTime F C U) = F.m U (C.boundary U) := by
  let T := radiusCylinderBoundaryTime F C U
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hRange : T ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    (hStop.2 (T,T) ⟨hStop.1,le_rfl,le_rfl⟩).2.1.1
  have hZeroRange : 0 ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨le_rfl,hRange.1.trans hRange.2⟩
  have hUinv : radiusCylinderOutgoingTimeInverse F C T = U :=
    hProps.2.1.2.2.1 U hEnd.2.1
  dsimp [T] at hUinv
  have hZero : radiusCylinderOutgoingTimeInverse F C 0 = C.a0 := by
    have h := hProps.2.1.2.2.1 C.a0 ⟨le_rfl,hC.1.le⟩
    simpa only [hNorm.1] using h
  have hIncomingZero := radiusCylinder_chart_boundary_inverse hSource hC hZeroRange
  rw [hZero] at hIncomingZero
  have hIncomingT := radiusCylinder_chart_boundary_inverse hSource hC hRange
  rw [hUinv] at hIncomingT
  refine ⟨?_,?_,?_⟩
  · change F.r (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
      (radiusCylinderIncomingTimeInverse F C 0) = F.r U (C.boundary C.a0)
    rw [hUinv, hIncomingZero]
  · change F.r (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
      (radiusCylinderIncomingTimeInverse F C (radiusCylinderBoundaryTime F C U)) = C.radius
    rw [hUinv, hIncomingT]
    exact (hC.2.2 U hEnd.2.1).2
  · change F.m (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C U))
      (radiusCylinderIncomingTimeInverse F C (radiusCylinderBoundaryTime F C U)) = F.m U (C.boundary U)
    rw [hUinv, hIncomingT]

end ExtensionPrinciple.Proofs
