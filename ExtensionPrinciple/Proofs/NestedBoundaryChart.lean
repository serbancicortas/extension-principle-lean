import ExtensionPrinciple.Proofs.CylinderChartBijection

/-! Every smaller radius boundary lies in the same fixed outer chart,
source TeX840–893. Containment and density positivity are proved from source
points and radii, rather than assumed properties of a boundary-curve carrier. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Smaller boundary points, their radius, and their positive proper-time
density are certified in the one outer chart on the actual inner interval. -/
theorem radiusCylinder_nested_boundary_chart {D : TriangleDomain} {F : NullFields}
    {C C' : Internal.RadiusCylinder} (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1)
    (hRadius : C'.radius ≤ C.radius) :
    ∀ u ∈ Set.Icc C'.a0 C'.a1,
      radiusCylinderChartMap F C (u,C'.boundary u) ∈ radiusCylinderChartPoints D F C ∧
      radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C u)
        (radiusCylinderIncomingTimeExtension F C (C'.boundary u)) = C'.radius ∧
      0 < -radiusCylinderOutgoingRate F C u (C'.boundary u) := by
  intro u hu
  have huOuter : u ∈ Set.Icc C.a0 C.a1 := ⟨hStart.trans hu.1,hu.2.trans hEnd⟩
  have hInner := hC'.2.2 u hu
  have hPoint : (u,C'.boundary u) ∈ Internal.cylinderPoints D F C := by
    exact ⟨hInner.1.1,huOuter,hInner.2.trans_le hRadius⟩
  have hForward := (radiusCylinder_chart_bijection hSource hC).1 _ hPoint
  have hRadiusEq := congrArg (fun p : Point => F.r p.1 p.2) hForward.2
  have hSignsInner := hSource.2.2.1 _ hInner.1.1
  have hSignsOuter := hSource.2.2.1 _ (hC.2.2 u huOuter).1.1
  refine ⟨hForward.1,?_,?_⟩
  · change F.r (radiusCylinderChartInverse F C (radiusCylinderChartMap F C
      (u,C'.boundary u))).1
      (radiusCylinderChartInverse F C (radiusCylinderChartMap F C (u,C'.boundary u))).2 = _
    exact hRadiusEq.trans hInner.2
  · dsimp [radiusCylinderOutgoingRate]
    exact neg_pos.mpr (div_neg_of_neg_of_pos hSignsInner.2.1 (neg_pos.mpr hSignsOuter.2.1))

end ExtensionPrinciple.Proofs
