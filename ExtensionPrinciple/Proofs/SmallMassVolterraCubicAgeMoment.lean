import ExtensionPrinciple.Proofs.SmallMassVolterraAgeMoment
import ExtensionPrinciple.Proofs.WeightedVolterraCubicAgeMoment

/-! Actual source cubic age moment, latest TeX1352–1366.
Continuity and incoming-column growth are internally produced. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_small_observation_cubic_age_moment_bound
    {ui κ K δ s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)))
    :
    (∫ σ in t..s, Real.sqrt (s-σ)/(radiusCylinderChartRadius F C σ t)^3) ≤
      (4*Real.sqrt 2/Real.sqrt (radiusCylinderChartRadius F C s t))/
        radiusCylinderChartRadius F C s t := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let I := Set.Icc t s
  let R : ℝ → ℝ := fun σ => radiusCylinderChartRadius F C σ t
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hts : t ≤ s := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1).2.2
  have hMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) I S := by
    intro σ hσ
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      hσ ⟨le_rfl,hσ.1⟩).1
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hCurve : ContinuousOn (fun σ : ℝ => (σ,t)) I :=
    continuousOn_id.prodMk continuousOn_const
  have hRcont : ContinuousOn R I := hFields.2.2.1.comp hCurve hMaps
  have hr : 0 < radiusCylinderChartRadius F C s t := hb0.trans_le hp.2.2
  have hGrowth : ∀ σ ∈ I,
      radiusCylinderChartRadius F C s t+(s-σ)/2 ≤ R σ := by
    intro σ hσ
    exact source_radiusCylinder_small_observation_weak_radius_growth
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hσ
  exact weightedVolterra_radius_cubic_age_moment_bound hts hr hRcont hGrowth

end ExtensionPrinciple.Proofs
