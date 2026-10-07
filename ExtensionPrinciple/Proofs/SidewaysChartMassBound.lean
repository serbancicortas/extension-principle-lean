import ExtensionPrinciple.Proofs.SidewaysChartMassIntegral
import ExtensionPrinciple.Proofs.SidewaysChartRadiusIntegral
import ExtensionPrinciple.Proofs.SidewaysChartMassDensity
import ExtensionPrinciple.Proofs.SidewaysChartEnergy
import ExtensionPrinciple.Proofs.ReducedIdentities
import ExtensionPrinciple.Proofs.SidewaysChartSliceContinuity
import ExtensionPrinciple.Proofs.SidewaysMassIntegration
import ExtensionPrinciple.Proofs.SidewaysChartDensitySliceContinuity

/-! Conditional source mass lower bound, latest TeX1143–1148.
The forcing condition is produced in P11; every estimate here is internal. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_stopped_chart_mass_lower_bound
    {ui U κ K q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hForcing : ∀ p ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
      q ≤ radiusCylinderChartShiftedBoundary F C c p.1 -
        ∫ σ in p.2..p.1, radiusCylinderChartRadialBoundary F C c σ) :
    κ*q^2/4 * (1/radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C U) 0 -
      1/radiusCylinderChartRadius F C (radiusCylinderBoundaryTime F C U)
        (radiusCylinderBoundaryTime F C U)) -
      K/2 * Internal.boundaryObservation F C c C.a0 C.a1 ≤
      radiusCylinderChartMass F C (radiusCylinderBoundaryTime F C U)
        (radiusCylinderBoundaryTime F C U) := by
  let T := radiusCylinderBoundaryTime F C U
  let J := Set.Icc 0 T
  let r := radiusCylinderChartRadius F C T
  let w := fun t => radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C T) (radiusCylinderIncomingTimeInverse F C t)
  let f := fun t => alphaRatio F
    (radiusCylinderOutgoingTimeInverse F C T) (radiusCylinderIncomingTimeInverse F C t)-c
  let e := fun t => (max (f t) 0)^2 * w t
  let d := radiusCylinderChartMassDensity F C T
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hCarrier : ∀ t ∈ J, (T,t) ∈ sidewaysTimeTriangle T :=
    fun t ht => ⟨ht.1,ht.2,le_rfl⟩
  have hMap : ContinuousOn (fun t : ℝ => (T,t)) J :=
    continuousOn_const.prodMk continuousOn_id
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hIn := hCalc.2.2.continuousOn.mono
    (fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.1.2.1)
  have hPair : ContinuousOn
      (fun t : ℝ => (radiusCylinderOutgoingTimeInverse F C T,
        radiusCylinderIncomingTimeInverse F C t)) J :=
    continuousOn_const.prodMk hIn
  have hPoint : ∀ t ∈ J,
      (radiusCylinderOutgoingTimeInverse F C T,radiusCylinderIncomingTimeInverse F C t)
        ∈ (originalTriangle ui).points :=
    fun t ht => (hStop.2 (T,t) (hCarrier t ht)).2.2.1.1
  have hr : ContinuousOn r J := hSource.2.1.1.comp hPair hPoint
  have hrPos : ∀ t ∈ J, 0 < r t :=
    fun t ht => hSource.2.1.2.2.2.2 _ (hStop.2 (T,t) (hCarrier t ht)).2.2.1
  have hRates := source_radiusCylinder_stopped_chart_rates_continuousOn hSource hC hEnd hEndOff c
  have hw : ContinuousOn w J := hRates.1.comp hMap hCarrier
  have hf : ContinuousOn f J :=
    (source_radiusCylinder_stopped_chart_alphaRatio_continuousOn
      hSource hC hEnd hEndOff).sub continuousOn_const
  have hwPos : ∀ t ∈ J, 0 < w t :=
    fun t ht => hRates.2.2 (T,t) (hCarrier t ht)
  have hd : ContinuousOn d J :=
    source_radiusCylinder_stopped_chart_massDensity_slice_continuousOn
      hSource hC hEnd hEndOff
  have hLower := source_radiusCylinder_stopped_chart_mass_density_lower_bound
    hSource hC hGeometry hEnd hEndOff c hq hκ hForcing
  have hPointwise : ∀ t ∈ J,
      w t*(κ*q^2/(4*(r t)^2)-(max (f t) 0)^2/2) ≤ d t := by
    intro t ht
    have hWeighted := mul_le_mul_of_nonneg_left (hLower (T,t) (hCarrier t ht)) (hwPos t ht).le
    rw [←mul_assoc,←mul_div_assoc] at hWeighted
    exact hWeighted
  have hRadius := source_radiusCylinder_stopped_chart_radius_integral hSource hC hEnd hEndOff
  have hMass := source_radiusCylinder_stopped_chartMass_integral hSource hC hEnd hEndOff
  change radiusCylinderChartMass F C T T-radiusCylinderChartMass F C T 0 = ∫ t in 0..T,d t at hMass
  change (∫ t in 0..T,w t/(r t)^2) = 1/r 0-1/r T at hRadius
  have hUinv := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.2.1 U hEnd.2.1
  have hEnergy := source_radiusCylinder_stopped_chart_positive_part_energy
    hSource hC hGeometry hEnd hEndOff c hq hForcing
  have hEnergy' : (∫ t in 0..T,e t) ≤ K*Internal.boundaryObservation F C c C.a0 C.a1 := by
    simpa only [T,e,f,w,hUinv] using hEnergy
  have hCert0 := hStop.2 (T,0) (hCarrier 0 ⟨le_rfl,hStop.1⟩)
  have hMu0 := (hSource.2.2.1 _ hCert0.2.2.1.1).2.2.1
  rw [mu_eq_mass_ratio_on hSource hCert0.2.2.1.1] at hMu0
  have hMassNumerator := mul_nonneg hMu0 (hrPos 0 ⟨le_rfl,hStop.1⟩).le
  change 0 ≤ 2*radiusCylinderChartMass F C T 0 / r 0 * r 0 at hMassNumerator
  rw [div_mul_cancel₀ _ (ne_of_gt (hrPos 0 ⟨le_rfl,hStop.1⟩))] at hMassNumerator
  have hMass0 : 0 ≤ radiusCylinderChartMass F C T 0 := by
    change 0 ≤ F.m (radiusCylinderOutgoingTimeInverse F C T)
      (radiusCylinderIncomingTimeInverse F C 0)
    exact nonneg_of_mul_nonneg_right hMassNumerator (by norm_num : 0 < (2 : ℝ))
  have hRadius' : (∫ t in 0..T,w t/(r t)^2) = (r 0)⁻¹-(r T)⁻¹ := by
    simpa only [one_div] using hRadius
  simpa only [one_div] using sideways_mass_integral_lower_bound hStop.1 hr hrPos hw hf hd
    hPointwise hRadius' hMass hEnergy' hMass0

end ExtensionPrinciple.Proofs
