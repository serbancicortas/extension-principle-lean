import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus

/-! Radius derivatives in the concrete P07 time chart, restricted to actual
chart points only. Source: latest TeX 831–844. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Actual coordinate points whose inverse image lies in the certified radius
cylinder. The coordinate rectangle is clipped by the source cylinder itself. -/
def radiusCylinderChartPoints (D : TriangleDomain) (F : NullFields)
    (C : Internal.RadiusCylinder) : Set Point :=
  {q | q.1 ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
    q.2 ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) ∧
    (radiusCylinderOutgoingTimeInverse F C q.1,
      radiusCylinderIncomingTimeInverse F C q.2) ∈ Internal.cylinderPoints D F C}

/-- Radius in the chart, defined only by pulling back to the original labels. -/
def radiusCylinderChartRadius (F : NullFields) (C : Internal.RadiusCylinder)
    (s t : ℝ) : ℝ :=
  F.r (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)

/-- Actual outgoing chart slice at a fixed incoming coordinate. -/
def radiusCylinderChartUSlice (D : TriangleDomain) (F : NullFields)
    (C : Internal.RadiusCylinder) (t : ℝ) : Set ℝ :=
  {s | (s,t) ∈ radiusCylinderChartPoints D F C}

/-- Actual incoming chart slice at a fixed outgoing coordinate. -/
def radiusCylinderChartTSlice (D : TriangleDomain) (F : NullFields)
    (C : Internal.RadiusCylinder) (s : ℝ) : Set ℝ :=
  {t | (s,t) ∈ radiusCylinderChartPoints D F C}

/-- The radius has its source-derived coordinate partials on each actual chart
slice. The derivative sets retain only points whose inverse labels are in the
cylinder, so no regularity is requested through a missing axis segment. -/
theorem radiusCylinder_chartRadius_partialDerivatives {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ∀ s t, (s,t) ∈ radiusCylinderChartPoints D F C →
      HasDerivWithinAt (fun x => radiusCylinderChartRadius F C x t)
        (F.nu (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t) /
          (-F.nu (radiusCylinderOutgoingTimeInverse F C s)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C s))))
        (radiusCylinderChartUSlice D F C t) s ∧
      HasDerivWithinAt (fun y => radiusCylinderChartRadius F C s y)
        (F.lambda (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t) /
          radiusCylinderEntryDensityExtension F C
            (radiusCylinderIncomingTimeInverse F C t))
        (radiusCylinderChartTSlice D F C s) t := by
  have hInvCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hRadiusU := hSource.2.2.2.1
  have hRadiusV := hSource.2.2.2.2.1
  intro s t hq
  change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
    t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) ∧
    (radiusCylinderOutgoingTimeInverse F C s,
      radiusCylinderIncomingTimeInverse F C t) ∈ Internal.cylinderPoints D F C at hq
  rcases hq with ⟨hs, ht, hOld⟩
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t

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
  have hOuterU := hRadiusU (u,v) hOld.1
  have hCompU := hOuterU.comp s hInnerU hUMaps
  have hInnerT := (hInvCalc.2.1 t ht).mono hTSubset
  have hOuterT := hRadiusV (u,v) hOld.1
  have hCompT := hOuterT.comp t hInnerT hTMaps
  constructor
  · convert hCompU using 1 <;>
      simp [radiusCylinderChartRadius, Function.comp_def, u, v, div_eq_mul_inv]
  · convert hCompT using 1 <;>
      simp [radiusCylinderChartRadius, Function.comp_def, u, v, div_eq_mul_inv]

end ExtensionPrinciple.Proofs
