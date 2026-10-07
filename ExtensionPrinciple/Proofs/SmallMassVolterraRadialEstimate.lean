import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingEstimate
import ExtensionPrinciple.Proofs.SmallMassWeakChartRates

/-! The actual radial derivative coefficient bound, latest TeX1313–1319.
The derivative interpretation is proved separately on the exact certified
radius image. Neither an incoming-rate nor a W estimate is a new premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_small_observation_radial_resolvent_bound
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
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let We := closedRegionContinuousExtension
      (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
    let B := radiusCylinderIncomingRate F C
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)
    0 ≤ (∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t))/B ∧
    (∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t))/B ≤
      16*M/(radiusCylinderChartRadius F C s t)^2 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let We := closedRegionContinuousExtension
    (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
  let B := radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)
  let r := radiusCylinderChartRadius F C s t
  let J := ∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t)
  change 0 ≤ J/B ∧ J/B ≤ 16*M/r^2
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hLate : K*C.radius ≤ s := hp.2.1.trans hChart.2.2
  have hRates := source_radiusCylinder_small_observation_weak_chart_rates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp.1 hLate hp.2.2
  have hB : (1:ℝ)/2 ≤ B := hRates.2.2.2.2.1
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hIntegral := source_radiusCylinder_small_observation_incoming_resolvent_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change 0 ≤ J ∧ J ≤ 8*M/r^2 at hIntegral
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hCoef : 0 ≤ 16*M/r^2 := div_nonneg (by positivity) (sq_nonneg r)
  refine ⟨div_nonneg hIntegral.1 hBpos.le, (div_le_iff₀ hBpos).2 ?_⟩
  calc
    J ≤ 8*M/r^2 := hIntegral.2
    _ = (16*M/r^2)*((1:ℝ)/2) := by ring
    _ ≤ (16*M/r^2)*B := mul_le_mul_of_nonneg_left hB hCoef

end ExtensionPrinciple.Proofs
