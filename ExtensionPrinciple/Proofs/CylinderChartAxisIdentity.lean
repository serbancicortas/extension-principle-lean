import ExtensionPrinciple.Proofs.CylinderAxisRateBounds
import ExtensionPrinciple.Proofs.GenericAxisLapseRelation

/-! The source regular-axis slope identity in the fixed chart,
source TeX1199–1207. Both null rates are the produced chart-partial
coefficients, and the axis identity is proved from the source class. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On a late slice the axis derivative is minus the outgoing radius rate
over the incoming radius rate, positive and bounded by the same P03 K. -/
theorem radiusCylinder_late_axis_slope_identity {ui : ℝ} {F : NullFields}
    {C : Internal.RadiusCylinder} {κ K s : ℝ}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : K * C.radius ≤ s) :
    let u := radiusCylinderOutgoingTimeInverse F C s
    HasDerivWithinAt (radiusCylinderChartAxisTime F C)
      (-radiusCylinderOutgoingRate F C u u / radiusCylinderIncomingRate F C u u)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
    0 < -radiusCylinderOutgoingRate F C u u / radiusCylinderIncomingRate F C u u ∧
      -radiusCylinderOutgoingRate F C u u / radiusCylinderIncomingRate F C u u ≤ K := by
  let u := radiusCylinderOutgoingTimeInverse F C s
  have hu := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1 s hs
  have hBoundary := hC.2.2 u hu
  have hBounds := (originalTriangle_mem_iff ui (u,C.boundary u)).mp hBoundary.1.1
  have hAxisPoint : (u,u) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u,u)).mpr ⟨hBounds.1,le_rfl,hBounds.2.2.1,hBounds.2.2.1.le⟩
  have hAxis := source_axis_nu_add_lambda hSource hBounds.1 hBounds.2.2.1
  have hAxisNu : F.nu u u = -F.lambda u u := by linarith only [hAxis]
  have hLambdaNe := (hSource.2.2.1 _ hAxisPoint).1.ne'
  have hNuNe := (hSource.2.2.1 _ hBoundary.1.1).2.1.ne
  have hUEnd : u ≤ C.boundary C.a1 :=
    hu.2.trans (hC.2.2 C.a1 ⟨hC.1.le,le_rfl⟩).1.2.le
  have hGNe := ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1 u hUEnd).2.ne'
  have hCoefficient : -radiusCylinderOutgoingRate F C u u /
      radiusCylinderIncomingRate F C u u =
      radiusCylinderEntryDensityExtension F C u / (-F.nu u (C.boundary u)) := by
    dsimp [radiusCylinderOutgoingRate,radiusCylinderIncomingRate]
    rw [hAxisNu]
    field_simp [hLambdaNe,hNuNe,hGNe]
  have hAxisFacts := (radiusCylinder_chartAxis_properties hSource hC).2 s hs
  have hBound := radiusCylinder_late_axis_derivative_bound hSource hC hGeometry hs hLate
  change HasDerivWithinAt (radiusCylinderChartAxisTime F C) _ _ _ ∧ _ ∧ _
  rw [hCoefficient]
  exact ⟨hAxisFacts.2.2.1,hAxisFacts.2.2.2,hBound⟩

end ExtensionPrinciple.Proofs
