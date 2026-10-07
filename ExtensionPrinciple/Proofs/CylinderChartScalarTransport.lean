import ExtensionPrinciple.Proofs.CylinderChartRadiusTransport

/-! Scalar-field transport to the fixed P07 characteristic chart, source
TeX831–844. Partial derivatives are asserted only at actual off-axis chart
points and on the corresponding clipped characteristic slices. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The source scalar field pulled back to the fixed time chart. -/
def radiusCylinderChartScalar (F : NullFields) (C : Internal.RadiusCylinder)
    (s t : ℝ) : ℝ :=
  F.phi (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)

/-- On actual off-axis chart points, the scalar has its source-derived
within-partials, and the radius-weighted coefficients reduce to the original
null derivatives divided by the chart lapse factors. -/
theorem radiusCylinder_chartScalar_partialDerivatives {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ∀ s t, (s,t) ∈ radiusCylinderChartPoints D F C →
      (radiusCylinderOutgoingTimeInverse F C s,
        radiusCylinderIncomingTimeInverse F C t) ∈ D.offAxis →
      HasDerivWithinAt (fun x => radiusCylinderChartScalar F C x t)
        ((F.zeta (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t) /
          F.r (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t)) /
          (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s))))
        (radiusCylinderChartUSlice D F C t) s ∧
      HasDerivWithinAt (fun y => radiusCylinderChartScalar F C s y)
        ((F.theta (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t) /
          F.r (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t)) /
          radiusCylinderEntryDensityExtension F C
            (radiusCylinderIncomingTimeInverse F C t))
        (radiusCylinderChartTSlice D F C s) t ∧
      radiusCylinderChartRadius F C s t *
          ((F.zeta (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderIncomingTimeInverse F C t) /
            F.r (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderIncomingTimeInverse F C t)) /
            (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
              (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))) =
        F.zeta (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t) /
          (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) ∧
      radiusCylinderChartRadius F C s t *
          ((F.theta (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderIncomingTimeInverse F C t) /
            F.r (radiusCylinderOutgoingTimeInverse F C s)
              (radiusCylinderIncomingTimeInverse F C t)) /
            radiusCylinderEntryDensityExtension F C
              (radiusCylinderIncomingTimeInverse F C t)) =
        F.theta (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t) /
          radiusCylinderEntryDensityExtension F C
            (radiusCylinderIncomingTimeInverse F C t) := by
  have hInvCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  rcases hSource.2.2.2 with ⟨_, _, hScalarU, hScalarV, _, _, _, _, _, _⟩
  have hInverseProperties := radiusCylinder_coordinate_inverse_properties hSource hC
  have hDensityExt := radiusCylinder_incomingTime_extension_properties hSource hC
  intro s t hq hOff
  change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
    t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) ∧
    (radiusCylinderOutgoingTimeInverse F C s,
      radiusCylinderIncomingTimeInverse F C t) ∈ Internal.cylinderPoints D F C at hq
  rcases hq with ⟨hs, ht, hOld⟩
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  have hvIcc : v ∈ Set.Icc C.a0 (C.boundary C.a1) :=
    hInverseProperties.2.2.2.1 t ht
  have hRadiusPos : 0 < F.r u v :=
    hSource.2.1.2.2.2.2 (u,v) hOff
  have hBoundaryOff := (hC.2.2 u hOld.2.1).1
  have hBoundarySigns := hSource.2.2.1 (u,C.boundary u) hBoundaryOff.1
  have hRhoPos : 0 < -F.nu u (C.boundary u) := neg_pos.mpr hBoundarySigns.2.1
  have hDensityPos : 0 < radiusCylinderEntryDensityExtension F C v :=
    (hDensityExt.2.1 v hvIcc.2).2
  have hRadiusPos' : 0 < F.r
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t) := by
    simpa [u, v] using hRadiusPos
  have hRhoPos' : 0 < -F.nu (radiusCylinderOutgoingTimeInverse F C s)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) := by
    simpa [u] using hRhoPos
  have hDensityPos' : 0 < radiusCylinderEntryDensityExtension F C
      (radiusCylinderIncomingTimeInverse F C t) := by
    simpa [v] using hDensityPos

  have hUSubset : radiusCylinderChartUSlice D F C t ⊆
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
    intro x hx
    change (x,t) ∈ radiusCylinderChartPoints D F C at hx
    change x ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧ _ ∧ _ at hx
    exact hx.1
  have hTSubset : radiusCylinderChartTSlice D F C s ⊆
      Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1) := by
    intro y hy
    change (s,y) ∈ radiusCylinderChartPoints D F C at hy
    change _ ∧ y ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) ∧ _ at hy
    exact hy.2.1
  have hUMaps : Set.MapsTo (radiusCylinderOutgoingTimeInverse F C)
      (radiusCylinderChartUSlice D F C t) (D.uSlice v) := by
    intro x hx
    change (x,t) ∈ radiusCylinderChartPoints D F C at hx
    change _ ∧ _ ∧
      (radiusCylinderOutgoingTimeInverse F C x,
        radiusCylinderIncomingTimeInverse F C t) ∈ Internal.cylinderPoints D F C at hx
    change (radiusCylinderOutgoingTimeInverse F C x,
      radiusCylinderIncomingTimeInverse F C t) ∈ D.points
    exact hx.2.2.1
  have hTMaps : Set.MapsTo (radiusCylinderIncomingTimeInverse F C)
      (radiusCylinderChartTSlice D F C s) (D.vSlice u) := by
    intro y hy
    change (s,y) ∈ radiusCylinderChartPoints D F C at hy
    change _ ∧ _ ∧
      (radiusCylinderOutgoingTimeInverse F C s,
        radiusCylinderIncomingTimeInverse F C y) ∈ Internal.cylinderPoints D F C at hy
    change (radiusCylinderOutgoingTimeInverse F C s,
      radiusCylinderIncomingTimeInverse F C y) ∈ D.points
    exact hy.2.2.1

  have hInnerU := (hInvCalc.1.1 s hs).mono hUSubset
  have hInnerT := (hInvCalc.2.1 t ht).mono hTSubset
  have hOuterU := hScalarU (u,v) hOff
  have hOuterT := hScalarV (u,v) hOff
  have hCompU := hOuterU.comp s hInnerU hUMaps
  have hCompT := hOuterT.comp t hInnerT hTMaps
  have hRadiusEq : radiusCylinderChartRadius F C s t = F.r u v := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hCompU using 1 <;>
      simp [radiusCylinderChartScalar, Function.comp_def, u, v, div_eq_mul_inv]
  · convert hCompT using 1 <;>
      simp [radiusCylinderChartScalar, Function.comp_def, u, v, div_eq_mul_inv]
  · rw [hRadiusEq]
    dsimp [u, v]
    field_simp [ne_of_gt hRadiusPos', ne_of_gt hRhoPos'] <;> ring_nf
  · rw [hRadiusEq]
    dsimp [u, v]
    field_simp [ne_of_gt hRadiusPos', ne_of_gt hDensityPos'] <;> ring_nf

end ExtensionPrinciple.Proofs
