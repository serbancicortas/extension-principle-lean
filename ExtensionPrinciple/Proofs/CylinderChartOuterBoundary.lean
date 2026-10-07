import ExtensionPrinciple.Proofs.CylinderChartBijection

/-! Actual outer boundary and radius derivatives in the one P07 chart,
sourceTeX831–850. These are derivatives of the concrete pullback, not just
lapse-quotient notation. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual outer boundary is t=s, with radius L and prescribed within
partial radius derivatives -1 and 1 on the certified chart slices. -/
theorem radiusCylinder_chart_outer_boundary {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
      (s,s) ∈ radiusCylinderChartPoints D F C ∧
      radiusCylinderChartRadius F C s s = C.radius ∧
      HasDerivWithinAt (fun x => radiusCylinderChartRadius F C x s) (-1)
        (radiusCylinderChartUSlice D F C s) s ∧
      HasDerivWithinAt (radiusCylinderChartRadius F C s) 1
        (radiusCylinderChartTSlice D F C s) s := by
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  intro s hs
  let u := radiusCylinderOutgoingTimeInverse F C s
  have hu : u ∈ Set.Icc C.a0 C.a1 := hProps.2.1.2.1 s hs
  have hTime : radiusCylinderBoundaryTime F C u = s := hProps.2.1.2.2.2 s hs
  have hB := hC.2.2 u hu
  have hP : (u,C.boundary u) ∈ Internal.cylinderPoints D F C := ⟨hB.1.1,hu,hB.2.le⟩
  have hMatch : radiusCylinderChartMap F C (u,C.boundary u) = (s,s) := by
    apply Prod.ext
    · exact hTime
    · exact ((hNorm.2.2 u hu).1).trans hTime
  have hForward := (radiusCylinder_chart_bijection hSource hC).1 _ hP
  rw [hMatch] at hForward
  have hInverse : radiusCylinderIncomingTimeInverse F C s = C.boundary u :=
    congrArg Prod.snd hForward.2
  have hRadius : radiusCylinderChartRadius F C s s = C.radius := by
    change F.r u (radiusCylinderIncomingTimeInverse F C s) = C.radius
    rw [hInverse]
    exact hB.2
  have hDeriv := radiusCylinder_chartRadius_partialDerivatives hSource hC s s hForward.1
  have hRates := hNorm.2.2 u hu
  have hNuRate : F.nu u (radiusCylinderIncomingTimeInverse F C s) /
      (-F.nu u (C.boundary u)) = -1 := by
    rw [hInverse]
    exact hRates.2.2.1
  have hLambdaRate : F.lambda u (radiusCylinderIncomingTimeInverse F C s) /
      radiusCylinderEntryDensityExtension F C (radiusCylinderIncomingTimeInverse F C s) = 1 := by
    rw [hInverse]
    exact hRates.2.2.2
  exact ⟨hForward.1,hRadius,hDeriv.1.congr_deriv hNuRate,hDeriv.2.congr_deriv hLambdaRate⟩

end ExtensionPrinciple.Proofs
