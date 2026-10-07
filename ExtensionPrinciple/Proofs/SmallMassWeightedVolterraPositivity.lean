import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraMap
import ExtensionPrinciple.Proofs.SmallMassVolterraCompact
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassWeakPotential
import ExtensionPrinciple.Proofs.ClosedRegionContinuousExtension
import ExtensionPrinciple.Proofs.ClosedRegionVolterraOrder

/-! Positivity of the actual source weighted Volterra action for every real
weight exponent, latest TeX1284–1306. The radius weights are nonnegative,
the source kernel is nonnegative on the integration region, and every
integration point remains in that region. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The concrete weighted source Volterra map preserves nonnegative
continuous functions for every real exponent. -/
theorem source_smallMassWeightedVolterraContinuousMap_nonneg
    {ui κ K δ q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    letI : CompactSpace (smallMassVolterraRegion ui F C K b0) :=
      isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
    ∀ g : C(smallMassVolterraRegion ui F C K b0,ℝ),
      (∀ x, 0 ≤ g x) →
      ∀ p : smallMassVolterraRegion ui F C K b0,
        0 ≤ smallMassWeightedVolterraContinuousMap hSource hC hK
          (by dsimp [b0,M]; positivity) q g p := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  change ∀ g : C(S,ℝ), (∀ x, 0 ≤ g x) →
    ∀ p : S, 0 ≤ smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q g p
  intro g hg p
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let R : Point → ℝ := fun z => radiusCylinderChartRadius F C z.1 z.2
  let V : Point → ℝ := fun z => radiusCylinderChartWavePotential F C z.1 z.2
  let Ext : Point → ℝ := closedRegionContinuousExtension hClosed g
  let H : Point → ℝ := fun z => R z^q*Ext z
  have hRpositive : ∀ z ∈ S, 0 < R z := by
    intro z hz
    exact hb0.trans_le hz.2.2
  have hRadiusWeight : ∀ z ∈ S, 0 ≤ R z^q := by
    intro z hz
    exact Real.rpow_nonneg (hRpositive z hz).le q
  have hRadiusInverseWeight : ∀ z ∈ S, 0 ≤ R z^(-q) := by
    intro z hz
    exact Real.rpow_nonneg (hRpositive z hz).le (-q)
  have hExtNonneg : ∀ z ∈ S, 0 ≤ Ext z := by
    intro z hz
    change 0 ≤ closedRegionContinuousExtension hClosed g z
    rw [closedRegionContinuousExtension_apply_eq hClosed g z hz]
    exact hg ⟨z,hz⟩
  have hHNonneg : ∀ z ∈ S, 0 ≤ H z := by
    intro z hz
    exact mul_nonneg (hRadiusWeight z hz) (hExtNonneg z hz)
  have hVNonneg : ∀ z ∈ S, 0 ≤ V z := by
    intro z hz
    change 0 ≤ radiusCylinderChartWavePotential F C z.1 z.2
    exact (source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hz).1
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC p.1.1 p.1.2).mp p.2.1
  have hts : p.1.2 ≤ p.1.1 := hChart.2.2
  have hPoints : ∀ σ ∈ Set.Icc p.1.2 p.1.1,
      ∀ z ∈ Set.Icc p.1.2 σ, (σ,z) ∈ S := by
    intro σ hσ z hz
    exact (smallMassVolterraRegion_integration_points
      hSource hC hK p.2 hσ hz).1
  have hIntegralNonneg := closedRegion_sidewaysVolterraOperator_nonneg
    hts hPoints hVNonneg hHNonneg
  rw [smallMassWeightedVolterraContinuousMap_apply]
  change 0 ≤ R p.1 ^ (-q)*sidewaysVolterraOperator V H p.1.1 p.1.2
  exact mul_nonneg (hRadiusInverseWeight p.1 p.2) hIntegralNonneg

end ExtensionPrinciple.Proofs
