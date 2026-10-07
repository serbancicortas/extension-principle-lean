import ExtensionPrinciple.Proofs.SidewaysChartRadialComparison
import ExtensionPrinciple.Proofs.SidewaysChartRateBound
import ExtensionPrinciple.Proofs.SidewaysChartRatesContinuity
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation
import ExtensionPrinciple.Proofs.SidewaysWeightedEnergy

/-! Actual final-outgoing-slice energy comparison, latest TeX1137–1140.
All continuity, positive rate, geometric rate bound and radial comparison
premises of the generic integral helper are discharged by source producers. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_stopped_chart_positive_part_energy
    {ui U κ K q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    (hq : 0 ≤ q)
    (hForcing : ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      q ≤ radiusCylinderChartShiftedBoundary F C c p.1 -
        ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ) :
    (∫ t in 0..radiusCylinderBoundaryTime F C U,
      (max (alphaRatio F U (radiusCylinderIncomingTimeInverse F C t)-c) 0)^2 *
        radiusCylinderIncomingRate F C U (radiusCylinderIncomingTimeInverse F C t)) ≤
      K * Internal.boundaryObservation F C c C.a0 C.a1 := by
  let T := radiusCylinderBoundaryTime F C U
  let f : ℝ → ℝ := fun t => alphaRatio F U (radiusCylinderIncomingTimeInverse F C t)-c
  let w : ℝ → ℝ := fun t => radiusCylinderIncomingRate F C U
    (radiusCylinderIncomingTimeInverse F C t)
  let g := radiusCylinderChartRadialBoundary F C c
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hT : 0 ≤ T := hStop.1
  have hUinv := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.2.1
    U hEnd.2.1
  have hCarrier : ∀ t ∈ Set.Icc 0 T, (T,t) ∈ sidewaysTimeTriangle T :=
    fun t ht => ⟨ht.1,ht.2,le_rfl⟩
  have hMap : ContinuousOn (fun t : ℝ => (T,t)) (Set.Icc 0 T) :=
    continuousOn_const.prodMk continuousOn_id
  have hRates := source_radiusCylinder_stopped_chart_rates_continuousOn
    hSource hC hEnd hEndOff c
  have hf : ContinuousOn f (Set.Icc 0 T) := by
    simpa only [Function.comp_def,T,f,w,hUinv] using hRates.2.1.comp hMap hCarrier
  have hw : ContinuousOn w (Set.Icc 0 T) := by
    simpa only [Function.comp_def,T,f,w,hUinv] using hRates.1.comp hMap hCarrier
  have hTop : T ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    (hStop.2 (T,T) ⟨hT,le_rfl,le_rfl⟩).2.1.1
  have hg : ContinuousOn g (Set.Icc 0 T) :=
    (radiusCylinder_chartObservation_fields_continuousOn hSource hC c).1.mono
      (Set.Icc_subset_Icc le_rfl hTop.2)
  have hwPos : ∀ t ∈ Set.Icc 0 T, 0 < w t := by
    intro t ht
    have hPos := hRates.2.2 (T,t) (hCarrier t ht)
    simpa only [T,f,w,g,hUinv] using hPos
  have hInv := source_radiusCylinder_stopped_chart_incomingRate_inv_le
    hSource hC hGeometry hEnd hEndOff
  have hwInv : ∀ t ∈ Set.Icc 0 T, (w t)⁻¹ ≤ K := by
    intro t ht
    have hBound := hInv (T,t) (hCarrier t ht)
    simpa only [T,f,w,g,hUinv] using hBound
  have hRadial := source_radiusCylinder_stopped_chart_radial_positive_part
    hSource hC hEnd hEndOff c hq hForcing
  have hPointwise : ∀ t ∈ Set.Icc 0 T, max (f t) 0 ≤ |g t|/w t := by
    intro t ht
    have hBound := hRadial (T,t) (hCarrier t ht)
    simpa only [T,f,w,g,hUinv] using hBound
  have hEnergy := sidewaysWeightedPositivePartEnergy_bound hT hf hg hw hwPos hwInv hPointwise
  have hBoundary := radiusCylinder_chartObservation_partial_radial_budget hSource hC c hTop
  have hK : 0 ≤ K :=
    (inv_pos.mpr (hwPos 0 ⟨le_rfl,hT⟩)).le.trans (hwInv 0 ⟨le_rfl,hT⟩)
  exact hEnergy.trans (mul_le_mul_of_nonneg_left hBoundary hK)

end ExtensionPrinciple.Proofs
