import ExtensionPrinciple.Proofs.CylinderChartRadiusTransport
import ExtensionPrinciple.Proofs.CylinderChartContainment

/-! Actual coordinate bijection of the clipped P07 cylinder, source824–850.
Every inverse identity is used only on its certified interval. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The one fixed auxiliary chart maps original labels to boundary-time labels. -/
def radiusCylinderChartMap (F : NullFields) (C : Internal.RadiusCylinder) (p : Point) : Point :=
  (radiusCylinderBoundaryTime F C p.1,radiusCylinderIncomingTimeExtension F C p.2)

/-- The actual inverse coordinate pair. -/
def radiusCylinderChartInverse (F : NullFields) (C : Internal.RadiusCylinder) (q : Point) : Point :=
  (radiusCylinderOutgoingTimeInverse F C q.1,radiusCylinderIncomingTimeInverse F C q.2)

/-- Source-cylinder points and clipped chart points correspond exactly,
with both inverse identities proved on those actual carriers. -/
theorem radiusCylinder_chart_bijection {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    (∀ p ∈ Internal.cylinderPoints D F C,
      radiusCylinderChartMap F C p ∈ radiusCylinderChartPoints D F C ∧
      radiusCylinderChartInverse F C (radiusCylinderChartMap F C p) = p) ∧
    (∀ q ∈ radiusCylinderChartPoints D F C,
      radiusCylinderChartInverse F C q ∈ Internal.cylinderPoints D F C ∧
      radiusCylinderChartMap F C (radiusCylinderChartInverse F C q) = q) := by
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  constructor
  · intro p hp
    have hLabels := radiusCylinder_point_label_bounds hSource hC hp
    have hLeftU := hProps.2.1.2.2.1 p.1 hp.2.1
    have hLeftV := hProps.2.2.2.2.1 p.2 ⟨hLabels.1,hLabels.2.2⟩
    have hU : radiusCylinderBoundaryTime F C p.1 ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
      rw [←hProps.2.1.1]
      exact ⟨p.1,hp.2.1,rfl⟩
    have hV : radiusCylinderIncomingTimeExtension F C p.2 ∈
        Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1) := by
      rw [←hProps.2.2.1]
      exact ⟨p.2,⟨hLabels.1,hLabels.2.2⟩,rfl⟩
    have hBack : radiusCylinderChartInverse F C (radiusCylinderChartMap F C p) = p := by
      apply Prod.ext
      · exact hLeftU
      · exact hLeftV
    refine ⟨?_,hBack⟩
    refine ⟨hU,hV,?_⟩
    change (radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C p.1),
      radiusCylinderIncomingTimeInverse F C (radiusCylinderIncomingTimeExtension F C p.2)) ∈
        Internal.cylinderPoints D F C
    rw [hLeftU,hLeftV]
    exact hp
  · intro q hq
    refine ⟨hq.2.2,?_⟩
    apply Prod.ext
    · exact hProps.2.1.2.2.2 q.1 hq.1
    · exact hProps.2.2.2.2.2 q.2 hq.2.1

end ExtensionPrinciple.Proofs
