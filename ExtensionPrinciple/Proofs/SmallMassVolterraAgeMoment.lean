import ExtensionPrinciple.Proofs.SmallMassWeightedVolterra
import ExtensionPrinciple.Proofs.WeightedVolterraRadiusAgeMoment

/-! Actual source age moment, latest TeX1291–1297.
Radius growth, potential estimate and all integrability are internally produced. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_small_observation_age_moment_bound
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
    (∫ σ in t..s, ∫ z in t..σ,
      radiusCylinderChartWavePotential F C σ z * Real.sqrt (s-σ)) ≤
      8*Real.sqrt 2*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/
        Real.sqrt (radiusCylinderChartRadius F C s t) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let I := Set.Icc t s
  let V : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2
  let R : ℝ → ℝ := fun σ => radiusCylinderChartRadius F C σ t
  let J : ℝ → ℝ := fun σ => ∫ z in t..σ, V (σ,z)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hPoints : ∀ σ ∈ I, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S := by
    intro σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1
  have hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hRregion := hFields.2.2.1
  have hVregion : ContinuousOn V S := hFields.2.2.2.2.1
  have hJcont : ContinuousOn J I :=
    closedRegion_inner_integral_continuousOn hClosed hVregion hts hPoints
  have hSqrt : ContinuousOn (fun σ : ℝ => Real.sqrt (s-σ)) I :=
    (continuousOn_const.sub continuousOn_id).sqrt
  have hWeightedJ : ContinuousOn (fun σ => J σ*Real.sqrt (s-σ)) I := hJcont.mul hSqrt
  have hCurve : ContinuousOn (fun σ : ℝ => (σ,t)) I :=
    continuousOn_id.prodMk continuousOn_const
  have hMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) I S :=
    fun σ hσ => hPoints σ hσ t ⟨le_rfl,hσ.1⟩
  have hRcont : ContinuousOn R I := hRregion.comp hCurve hMaps
  have hr : 0 < radiusCylinderChartRadius F C s t := hb0.trans_le hp.2.2
  have hGrowth : ∀ σ ∈ I,
      radiusCylinderChartRadius F C s t+(s-σ)/2 ≤ R σ := by
    intro σ hσ
    exact source_radiusCylinder_small_observation_weak_radius_growth
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hσ
  have hRpos : ∀ σ ∈ I, 0 < R σ := by
    intro σ hσ
    have hg := hGrowth σ hσ
    linarith only [hr,hg,hσ.2]
  have hMomentCont : ContinuousOn (fun σ => Real.sqrt (s-σ)/(R σ)^2) I :=
    hSqrt.div (hRcont.pow 2) (fun σ hσ => pow_ne_zero 2 (hRpos σ hσ).ne')
  have hScaledCont : ContinuousOn (fun σ => 2*M*(Real.sqrt (s-σ)/(R σ)^2)) I :=
    continuousOn_const.mul hMomentCont
  have hInner : ∀ σ ∈ I, J σ ≤ 2*M/(R σ)^2 := by
    intro σ hσ
    have hRaw := source_radiusCylinder_small_observation_radial_volterra_bound
      (q := 0) hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hσ
      (by norm_num)
    have hPower : (R σ)^(-(2:ℝ)) = 1/(R σ)^2 := by
      calc
        (R σ)^(-(2:ℝ)) = ((R σ)^(2:ℝ))⁻¹ := Real.rpow_neg (hRpos σ hσ).le 2
        _ = ((R σ)^(2:ℕ))⁻¹ := congrArg (fun d : ℝ => d⁻¹) (Real.rpow_natCast (R σ) 2)
        _ = 1/(R σ)^2 := (one_div ((R σ)^2)).symm
    change (∫ z in t..σ, V (σ,z)*(radiusCylinderChartRadius F C σ z)^(0:ℝ)) ≤
      (4*M/(2-0))*(R σ)^(0-2:ℝ) at hRaw
    norm_num only [Real.rpow_zero,mul_one,sub_zero,zero_sub] at hRaw
    rw [hPower] at hRaw
    convert hRaw using 1 <;> ring
  have hCompare := intervalIntegral.integral_mono_on (μ := volume) hts
    (hWeightedJ.intervalIntegrable_of_Icc hts) (hScaledCont.intervalIntegrable_of_Icc hts)
    (fun σ hσ => by
      have h := mul_le_mul_of_nonneg_right (hInner σ hσ) (Real.sqrt_nonneg (s-σ))
      convert h using 1 <;> ring)
  have hMoment := weightedVolterra_radius_age_moment_bound hts hr hRcont hGrowth
  calc
    (∫ σ in t..s, ∫ z in t..σ, radiusCylinderChartWavePotential F C σ z*Real.sqrt (s-σ))
      = ∫ σ in t..s, J σ*Real.sqrt (s-σ) := by
          apply intervalIntegral.integral_congr
          intro σ hσ
          exact intervalIntegral.integral_mul_const _ _
    _ ≤ ∫ σ in t..s, 2*M*(Real.sqrt (s-σ)/(R σ)^2) := hCompare
    _ = 2*M*(∫ σ in t..s, Real.sqrt (s-σ)/(R σ)^2) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ 2*M*(4*Real.sqrt 2/Real.sqrt (radiusCylinderChartRadius F C s t)) :=
      mul_le_mul_of_nonneg_left hMoment (by positivity)
    _ = 8*Real.sqrt 2*M/Real.sqrt (radiusCylinderChartRadius F C s t) := by ring

end ExtensionPrinciple.Proofs
