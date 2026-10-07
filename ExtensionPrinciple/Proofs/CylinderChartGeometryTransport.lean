import ExtensionPrinciple.Proofs.CylinderChartBijection
import ExtensionPrinciple.Proofs.NestedBoundaryChart

/-! The P03 geometric margin and every contained smaller-cylinder ray ratio
retain exactly the same constants in the one fixed chart, source TeX859–891.
The positive incoming-coordinate factor cancels; no uniform bound on ds/du
is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The same P03 kappa margin and K ray comparison hold throughout the fixed
chart, including the rays through every contained smaller radius boundary. -/
theorem radiusCylinder_chart_geometry_margin_and_ratios {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder} {κ K : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hGeometry : Internal.CylinderGeometry D F C κ K) :
    (∀ q ∈ radiusCylinderChartPoints D F C,
      κ ≤ 1 - mu F (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) ∧
    (∀ C' : Internal.RadiusCylinder, Internal.IsRadiusCylinder D F C' →
      C.a0 ≤ C'.a0 → C'.a1 ≤ C.a1 → C'.radius ≤ C.radius →
      ∀ u0 ∈ Set.Icc C'.a0 C'.a1,
      ∀ u ∈ Set.Icc u0 (min C'.a1 (C'.boundary u0)),
        radiusCylinderIncomingRate F C u0 (C'.boundary u0) /
          radiusCylinderIncomingRate F C u (C'.boundary u0) ≤ K) := by
  constructor
  · intro q hq
    exact hGeometry.1 _ ((radiusCylinder_chart_bijection hSource hC).2 q hq).1
  · intro C' hC' hStart hEnd hRadius u0 hu0 u hu
    have hRay := hGeometry.2 C' hC' hStart hEnd hRadius
    have hEntry := hC'.2.2 u0 hu0
    have hPoint : (u0,C'.boundary u0) ∈ Internal.cylinderPoints D F C :=
      ⟨hEntry.1.1,⟨hStart.trans hu0.1,hu0.2.trans hEnd⟩,hEntry.2.trans_le hRadius⟩
    have hLabels := radiusCylinder_point_label_bounds hSource hC hPoint
    have hGNe := ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1
      (C'.boundary u0) hLabels.2.2).2.ne'
    dsimp [radiusCylinderIncomingRate]
    rw [div_div_div_cancel_right₀ hGNe]
    exact hRay.1 u0 hu0 u hu

end ExtensionPrinciple.Proofs
