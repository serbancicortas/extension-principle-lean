import ExtensionPrinciple.Proofs.SidewaysChartFirstDerivatives
import ExtensionPrinciple.Proofs.BoundaryObservationDerivatives
import ExtensionPrinciple.Proofs.CylinderChartOuterBoundary

/-! Actual outer-boundary trace and tangential law for the sideways identity,
latest TeX839,854–855,895,1110–1119. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The literal source radial trace at the normalized outer boundary. -/
def radiusCylinderChartRadialBoundary (F : NullFields) (C : Internal.RadiusCylinder)
    (c s : ℝ) : ℝ :=
  alphaRatio F (radiusCylinderOutgoingTimeInverse F C s)
    (C.boundary (radiusCylinderOutgoingTimeInverse F C s))-c

/-- The diagonal is the actual outer boundary, and its tangential derivative
is the incoming partial plus the radial trace. -/
theorem radiusCylinder_chart_sideways_boundary
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) (c : ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) :
    radiusCylinderChartShiftedScalar F C c s s = radiusCylinderChartShiftedBoundary F C c s ∧
      (radiusCylinderChartShiftedScalarT F C c s s = radiusCylinderChartRadialBoundary F C c s) ∧
      HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c)
        (radiusCylinderChartShiftedScalarS F C c s s +
          radiusCylinderChartRadialBoundary F C c s)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s := by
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
  have hIncoming : radiusCylinderIncomingTimeInverse F C s = C.boundary u :=
    congrArg Prod.snd hForward.2
  have hNuNe : F.nu u (C.boundary u) ≠ 0 :=
    (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1.ne
  have hLamNe := (hSource.2.2.1 _ (hC.2.2 u hu).1.1).1.ne'
  refine ⟨?_,?_,?_⟩
  · change Internal.shiftedScalar F c u (radiusCylinderIncomingTimeInverse F C s) =
      Internal.shiftedScalar F c u (C.boundary u)
    rw [hIncoming]
  · change (F.lambda u (radiusCylinderIncomingTimeInverse F C s)*
        (F.phi u (radiusCylinderIncomingTimeInverse F C s)-c)+
        F.theta u (radiusCylinderIncomingTimeInverse F C s))/
        radiusCylinderEntryDensityExtension F C (radiusCylinderIncomingTimeInverse F C s) =
      alphaRatio F u (C.boundary u)-c
    rw [hIncoming,(hNorm.2.2 u hu).2.1]
    dsimp [alphaRatio,alpha]
    field_simp [hLamNe]
    ring
  · have hDeriv := radiusCylinder_chartShiftedBoundary_hasDerivWithinAt hSource hC c hs
    apply hDeriv.congr_deriv
    change F.zeta u (C.boundary u)/(-F.nu u (C.boundary u)) +
      scalarRatio F u (C.boundary u) =
      (F.nu u (radiusCylinderIncomingTimeInverse F C s)*
        (F.phi u (radiusCylinderIncomingTimeInverse F C s)-c)+
        F.zeta u (radiusCylinderIncomingTimeInverse F C s))/(-F.nu u (C.boundary u)) +
      (alphaRatio F u (C.boundary u)-c)
    rw [hIncoming]
    dsimp [alphaRatio,alpha,scalarRatio]
    field_simp [hNuNe,hLamNe]
    ring

end ExtensionPrinciple.Proofs
