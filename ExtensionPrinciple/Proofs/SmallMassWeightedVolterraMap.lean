import ExtensionPrinciple.Proofs.SmallMassVolterraOperatorContinuity
import ExtensionPrinciple.Proofs.ClosedRegionContinuousExtension
import Mathlib.Topology.ContinuousMap.Compact

/-! Concrete weighted Volterra action on continuous functions on the
certified source region, latest TeX1284–1305. The formula is multiplication
by r^(-q), the literal source double integral, and multiplication by r^q.
A proved continuous test-function extension is used only at certified points.
No operator norm, fixed point, or source resolvent is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The literal weighted operator realized as an actual continuous function.
Its continuity is derived from the source-region producers. -/
def smallMassWeightedVolterraContinuousMap
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (q : ℝ)
    (f : C(smallMassVolterraRegion ui F C K b0,ℝ)) :
    C(smallMassVolterraRegion ui F C K b0,ℝ) := by
  let S := smallMassVolterraRegion ui F C K b0
  have hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let fe := closedRegionContinuousExtension hClosed f
  let r : Point → ℝ := fun p => radiusCylinderChartRadius F C p.1 p.2
  let H : Point → ℝ := fun p => r p^q * fe p
  have hRadius : ContinuousOn r S :=
    (source_smallMassVolterraRegion_fields_continuousOn (K := K) hSource hC hb0 0).2.2.1
  have hPositive : ∀ p ∈ S, 0 < r p :=
    fun p hp => hb0.trans_le hp.2.2
  have hWeight : ContinuousOn (fun p => r p^q) S :=
    hRadius.rpow_const (fun p hp => Or.inl (hPositive p hp).ne')
  have hInverseWeight : ContinuousOn (fun p => r p^(-q)) S :=
    hRadius.rpow_const (fun p hp => Or.inl (hPositive p hp).ne')
  have hH : ContinuousOn H S := hWeight.mul fe.continuous.continuousOn
  have hOperator : ContinuousOn (fun p : Point => sidewaysVolterraOperator
      (fun z : Point => radiusCylinderChartWavePotential F C z.1 z.2)
      H p.1 p.2) S :=
    source_smallMassVolterraOperator_continuousOn hSource hC hK hb0 hH
  have hOutput := hInverseWeight.mul hOperator
  exact ⟨fun p => r p^(-q) * sidewaysVolterraOperator
    (fun z : Point => radiusCylinderChartWavePotential F C z.1 z.2)
    H p.1.1 p.1.2, continuousOn_iff_continuous_restrict.mp hOutput⟩

/-- The realization has its exact literal weighted integral formula. -/
theorem smallMassWeightedVolterraContinuousMap_apply
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (q : ℝ)
    (f : C(smallMassVolterraRegion ui F C K b0,ℝ))
    (p : smallMassVolterraRegion ui F C K b0) :
    smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f p =
      (radiusCylinderChartRadius F C p.1.1 p.1.2)^(-q) *
      sidewaysVolterraOperator
        (fun z : Point => radiusCylinderChartWavePotential F C z.1 z.2)
        (fun z : Point => (radiusCylinderChartRadius F C z.1 z.2)^q *
          closedRegionContinuousExtension
            (smallMassVolterraRegion_isCompact hSource hC hK).isClosed f z)
        p.1.1 p.1.2 := by
  rfl

end ExtensionPrinciple.Proofs
