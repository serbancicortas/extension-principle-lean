import ExtensionPrinciple.Proofs.NestedBoundaryChart
import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport
import ExtensionPrinciple.Proofs.NestedBoundaryMeasureTransport
import ExtensionPrinciple.Proofs.SidewaysChartFirstDerivatives
import ExtensionPrinciple.Proofs.BoundaryObservationContinuity

/-! The literal nested-boundary observation density in the unchanged outer
chart, latest TeX 1455–1469. This is an algebraic identity of actual source
fields at certified boundary points; no estimate or density-curve identity is
assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The nested boundary's observation density splits into its radial trace
and the outer-chart incoming derivative, with both lapse factors retained. -/
theorem radiusCylinder_nested_boundary_scalar_flux_identity
    {D : TriangleDomain} {F : NullFields}
    {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
    (hRadius : C'.radius ≤ C.radius)
    (c u : ℝ) (hu : u ∈ Set.Icc C'.a0 C'.a1) :
    let s := radiusCylinderBoundaryTime F C u
    let t := radiusCylinderIncomingTimeExtension F C (C'.boundary u)
    let rho := nestedBoundaryDurationDensity F C C' s
    let psiS := radiusCylinderChartShiftedScalarS F C c s t
    let psiR := alphaRatio F u (C'.boundary u)-c
    0 < rho ∧
      rho = -radiusCylinderOutgoingRate F C u (C'.boundary u) ∧
      nestedBoundaryObservationDensity F C C' c s =
        rho*psiR^2+(psiS+rho*psiR)^2/rho := by
  let s := radiusCylinderBoundaryTime F C u
  let t := radiusCylinderIncomingTimeExtension F C (C'.boundary u)
  let rho := nestedBoundaryDurationDensity F C C' s
  let psiS := radiusCylinderChartShiftedScalarS F C c s t
  let psiR := alphaRatio F u (C'.boundary u)-c
  change 0 < rho ∧
      rho = -radiusCylinderOutgoingRate F C u (C'.boundary u) ∧
      nestedBoundaryObservationDensity F C C' c s =
        rho*psiR^2+(psiS+rho*psiR)^2/rho

  have huOuter : u ∈ Set.Icc C.a0 C.a1 :=
    ⟨hStart.trans hu.1, hu.2.trans hEnd⟩
  have hInner := hC'.2.2 u hu
  have hChart := radiusCylinder_nested_boundary_chart hSource hC hC'
    hStart hEnd hRadius u hu
  have hPoint : (u,C'.boundary u) ∈ Internal.cylinderPoints D F C :=
    ⟨hInner.1.1,huOuter,hInner.2.trans_le hRadius⟩
  have hInverse := (radiusCylinder_chart_bijection hSource hC).1
    (u,C'.boundary u) hPoint
  have hInversePair : radiusCylinderChartInverse F C
      (radiusCylinderChartMap F C (u,C'.boundary u)) = (u,C'.boundary u) := hInverse.2
  have hS : radiusCylinderOutgoingTimeInverse F C s = u := by
    exact congrArg Prod.fst hInversePair
  have hT : radiusCylinderIncomingTimeInverse F C t = C'.boundary u := by
    exact congrArg Prod.snd hInversePair

  have hInnerSigns := hSource.2.2.1 (u,C'.boundary u) hInner.1.1
  have hOuterSigns := hSource.2.2.1 (u,C.boundary u) (hC.2.2 u huOuter).1.1
  have hNPos : 0 < -F.nu u (C'.boundary u) := neg_pos.mpr hInnerSigns.2.1
  have hBPos : 0 < -F.nu u (C.boundary u) := neg_pos.mpr hOuterSigns.2.1
  have hLambdaPos : 0 < F.lambda u (C'.boundary u) := hInnerSigns.1

  have hRhoFormula : rho =
      (-F.nu u (C'.boundary u))/(-F.nu u (C.boundary u)) := by
    dsimp [rho,nestedBoundaryDurationDensity,s]
    rw [hS]
  have hRate : radiusCylinderOutgoingRate F C u (C'.boundary u) = -rho := by
    dsimp [radiusCylinderOutgoingRate]
    rw [hRhoFormula]
    ring
  have hRhoPos : 0 < rho := by
    simpa only [hRate,neg_neg] using hChart.2.2
  have hRhoRate : rho = -radiusCylinderOutgoingRate F C u (C'.boundary u) := by
    rw [hRate]
    ring

  have hAlphaSplit : alphaRatio F u (C'.boundary u) =
      F.phi u (C'.boundary u)+scalarRatio F u (C'.boundary u) := by
    dsimp [alphaRatio,alpha,scalarRatio]
    field_simp [ne_of_gt hLambdaPos] <;> ring
  have hPsiSFormula : psiS =
      (F.nu u (C'.boundary u)*(F.phi u (C'.boundary u)-c)+
        F.zeta u (C'.boundary u))/(-F.nu u (C.boundary u)) := by
    dsimp [psiS,radiusCylinderChartShiftedScalarS,s,t]
    rw [hS,hT]
  have hObservationFormula : nestedBoundaryObservationDensity F C C' c s =
      ((-F.nu u (C'.boundary u))*(alphaRatio F u (C'.boundary u)-c)^2+
        (F.zeta u (C'.boundary u)-F.nu u (C'.boundary u)*
          scalarRatio F u (C'.boundary u))^2/(-F.nu u (C'.boundary u)))/
        (-F.nu u (C.boundary u)) := by
    dsimp [nestedBoundaryObservationDensity,sourceBoundaryObservationDensity,
      Internal.boundaryTrace,s]
    rw [hS]

  refine ⟨hRhoPos,hRhoRate,?_⟩
  rw [hObservationFormula,hRhoFormula,hPsiSFormula]
  dsimp only [psiR]
  rw [hAlphaSplit]
  field_simp [ne_of_gt hNPos,ne_of_gt hBPos,ne_of_gt hLambdaPos] <;> ring

end ExtensionPrinciple.Proofs
