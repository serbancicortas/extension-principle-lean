import ExtensionPrinciple.Proofs.SidewaysChartVolterraIdentity
import ExtensionPrinciple.Proofs.SidewaysVolterraComparison

/-! Actual sideways positivity comparison, latest TeX1123–1133.
The local boundary-forcing inequality is discharged by the observation proof;
it is not an additional frozen-root hypothesis. Qualitative coefficient bounds
are obtained here by compactness rather than assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_stopped_chart_positive_forcing
    {ui U q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    (hq : 0 ≤ q)
    (hForcing : ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      q ≤ radiusCylinderChartShiftedBoundary F C c p.1 -
        ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ) :
    ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      q ≤ radiusCylinderChartShiftedScalar F C c p.1 p.2 := by
  let T := radiusCylinderBoundaryTime F C U
  let K : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2
  let f : Point → ℝ := fun p => radiusCylinderChartShiftedScalar F C c p.1 p.2
  have hT := (source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff).1
  have hFields := source_radiusCylinder_stopped_chart_fields hSource hC hEnd hEndOff c
  have hCompact := sidewaysTimeTriangle_isCompact hT
  obtain ⟨A₀,hA₀⟩ := hCompact.exists_bound_of_continuousOn hFields.2.1
  obtain ⟨M₀,hM₀⟩ := hCompact.exists_bound_of_continuousOn hFields.1
  let A := max A₀ 0
  let M := max M₀ 0
  have hKBound : ∀ p ∈ sidewaysTimeTriangle T, |K p| ≤ A := by
    intro p hp
    have hBound : |K p| ≤ A₀ := by simpa only [Real.norm_eq_abs] using hA₀ p hp
    exact hBound.trans (le_max_left _ _)
  have hfBound : ∀ p ∈ sidewaysTimeTriangle T, |f p| ≤ M := by
    intro p hp
    have hBound : |f p| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ p hp
    exact hBound.trans (le_max_left _ _)
  have hIntegral : ∀ p ∈ sidewaysTimeTriangle T,
      q+sidewaysVolterraOperator K f p.1 p.2 ≤ f p := by
    intro p hp
    have hEq := source_radiusCylinder_stopped_chart_volterra_identity
      hSource hC hEnd hEndOff c hp
    have hForce := hForcing p hp
    change f p = radiusCylinderChartShiftedBoundary F C c p.1 -
      (∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ) +
      sidewaysVolterraOperator K f p.1 p.2 at hEq
    linarith only [hEq,hForce]
  exact sidewaysVolterra_forcing_lower_bound hT (le_max_right _ _) (le_max_right _ _)
    hq hFields.2.1 hKBound hFields.2.2 hFields.1 hfBound hIntegral

end ExtensionPrinciple.Proofs
