import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.SmallMassVolterraAgeMoment
import ExtensionPrinciple.Proofs.SmallMassWeakPotential
import ExtensionPrinciple.Proofs.SmallMassWeakChartRates
import ExtensionPrinciple.Proofs.SmallMassWeakRadiusGrowth
import ExtensionPrinciple.Proofs.ClosedRegionContinuousExtension

/-! Incoming Volterra estimate for the actual source resolvent, latest
TeX1313–1319. The chart potential and resolvent bounds are produced on the
actual entered source region; the age comparison supplies the final integral. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The incoming derivative integral of the source resolvent is nonnegative
and bounded by the inverse-square radius scale. -/
theorem source_radiusCylinder_small_observation_incoming_resolvent_bound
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
    0 ≤ (∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t *
        closedRegionContinuousExtension
          (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
          (smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
            hMass hBudget hδ hObservation) (σ,t)) ∧
    (∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t *
        closedRegionContinuousExtension
          (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
          (smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
            hMass hBudget hδ hObservation) (σ,t)) ≤
      8*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/
        (radiusCylinderChartRadius F C s t)^2 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We : C(Point,ℝ) := closedRegionContinuousExtension hClosed W
  let V : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2
  let vf : ℝ → ℝ := fun σ => V (σ,t)
  let wf : ℝ → ℝ := fun σ => We (σ,t)
  let R : ℝ → ℝ := fun σ => radiusCylinderChartRadius F C σ t
  let I := Set.Icc t s
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  rcases hFields with ⟨_hInverseCont,_hOff,hRadiusRegion,_hShift,hVRegion,_hOutgoing,_hIncoming⟩
  have hPoints : ∀ σ ∈ I, (σ,t) ∈ S := by
    intro σ hσ
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      hσ ⟨le_rfl,hσ.1⟩).1
  have hCurve : ContinuousOn (fun σ : ℝ => (σ,t)) I :=
    continuousOn_id.prodMk continuousOn_const
  have hMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) I S := hPoints
  have hVContinuous : ContinuousOn vf I := by
    change ContinuousOn (fun σ : ℝ =>
      radiusCylinderChartWavePotential F C (σ,t).1 (σ,t).2) I
    exact hVRegion.comp hCurve hMaps
  have hWContinuous : ContinuousOn wf I :=
    We.continuous.comp_continuousOn hCurve
  have hIntegrandContinuous : ContinuousOn (fun σ => vf σ*wf σ) I :=
    hVContinuous.mul hWContinuous
  have hRContinuous : ContinuousOn R I := by
    change ContinuousOn (fun σ : ℝ =>
      radiusCylinderChartRadius F C (σ,t).1 (σ,t).2) I
    exact hRadiusRegion.comp hCurve hMaps
  have hIntegrandInterval : IntervalIntegrable (fun σ => vf σ*wf σ) volume t s :=
    hIntegrandContinuous.intervalIntegrable_of_Icc hts
  have hr : 0 < radiusCylinderChartRadius F C s t :=
    lt_of_lt_of_le hb0 hp.2.2
  have hGrowth : ∀ σ ∈ I,
      radiusCylinderChartRadius F C s t+(s-σ)/2 ≤ R σ := by
    intro σ hσ
    exact source_radiusCylinder_small_observation_weak_radius_growth
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hσ
  have hRpositive : ∀ σ ∈ I, 0 < R σ := by
    intro σ hσ
    have hg := hGrowth σ hσ
    linarith only [hr,hg,hσ.2]
  have hAge := weightedVolterra_radius_age_comparison hts hr
    (by norm_num : (-1:ℝ)<1) hRContinuous hGrowth
  have hSpec := smallMassVolterraUnitResolvent_spec hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  change W = ContinuousMap.const _ 1 +
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ∧
    (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧
    (∀ W' : C(S,ℝ), W' = ContinuousMap.const _ 1 +
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W' → W' = W) at hSpec
  have hWBounds : ∀ σ ∈ I, 1 ≤ wf σ ∧ wf σ ≤ 2 := by
    intro σ hσ
    have hExt := closedRegionContinuousExtension_apply_eq hClosed W (σ,t) (hPoints σ hσ)
    change 1 ≤ We (σ,t) ∧ We (σ,t) ≤ 2
    rw [hExt]
    exact hSpec.2.1 ⟨(σ,t),hPoints σ hσ⟩
  have hVBounds : ∀ σ ∈ I, 0 ≤ vf σ ∧ vf σ ≤ 4*M/(R σ)^3 := by
    intro σ hσ
    have hPoint := hPoints σ hσ
    have hWeak := source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hPoint
    have hRates := source_radiusCylinder_small_observation_weak_chart_rates
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
      hPoint.1
      (hPoint.2.1.trans
        ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
          hSource hC σ t).mp hPoint.1).2.2)
      hPoint.2.2
    have hRate : radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C σ)
        (radiusCylinderIncomingTimeInverse F C t) ≤ 1 := hRates.2.2.2.2.2
    have hRposσ : 0 < R σ := hRpositive σ hσ
    have hCoef : 0 ≤ 4*M := by positivity
    have hProduct : 4*M*radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C σ)
        (radiusCylinderIncomingTimeInverse F C t) ≤ 4*M := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hRate hCoef
    have hWeakUpper : vf σ ≤
        (4*M*radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C σ)
          (radiusCylinderIncomingTimeInverse F C t))/(R σ)^3 := by
      simpa only [vf,R] using hWeak.2
    have hSimple : vf σ ≤ 4*M/(R σ)^3 := by
      calc
        vf σ ≤ (4*M*radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C σ)
          (radiusCylinderIncomingTimeInverse F C t))/(R σ)^3 := hWeakUpper
        _ ≤ (4*M)/(R σ)^3 := div_le_div_of_nonneg_right
          hProduct (pow_nonneg hRposσ.le 3)
    exact ⟨by simpa only [vf] using hWeak.1, hSimple⟩
  have hPointwise : ∀ σ ∈ I,
      0 ≤ vf σ*wf σ ∧ vf σ*wf σ ≤ (8*M)*R σ^((-1:ℝ)-2) := by
    intro σ hσ
    have hV := hVBounds σ hσ
    have hW := hWBounds σ hσ
    have hPow3 : R σ ^ (-3:ℝ) = 1/(R σ)^3 := by
      calc
        R σ ^ (-3:ℝ) = ((R σ)^(3:ℝ))⁻¹ := Real.rpow_neg (hRpositive σ hσ).le 3
        _ = ((R σ)^(3:ℕ))⁻¹ :=
          congrArg (fun x : ℝ => x⁻¹) (Real.rpow_natCast (R σ) 3)
        _ = 1/(R σ)^3 := (one_div ((R σ)^3)).symm
    have hRpow : R σ^((-1:ℝ)-2) = 1/(R σ)^3 := by
      rw [show (-1:ℝ)-2 = (-3:ℝ) by norm_num]
      exact hPow3
    refine ⟨mul_nonneg hV.1 (le_trans (by norm_num) hW.1), ?_⟩
    calc
      vf σ*wf σ ≤ vf σ*2 := mul_le_mul_of_nonneg_left hW.2 hV.1
      _ ≤ (4*M/(R σ)^3)*2 := mul_le_mul_of_nonneg_right hV.2 (by norm_num)
      _ = (8*M)*R σ^((-1:ℝ)-2) := by rw [hRpow]; ring
  have hRightContinuous : ContinuousOn (fun σ => (8*M)*R σ^((-1:ℝ)-2)) I := by
    refine continuousOn_const.mul (hRContinuous.rpow_const ?_)
    intro σ hσ
    exact Or.inl (ne_of_gt (hRpositive σ hσ))
  have hRightInterval : IntervalIntegrable
      (fun σ => (8*M)*R σ^((-1:ℝ)-2)) volume t s :=
    hRightContinuous.intervalIntegrable_of_Icc hts
  have hCompare := intervalIntegral.integral_mono_on hts hIntegrandInterval hRightInterval
    (fun σ hσ => (hPointwise σ hσ).2)
  have hScale :
      (∫ σ in t..s, (8*M)*R σ^((-1:ℝ)-2)) =
        (8*M)*(∫ σ in t..s, R σ^((-1:ℝ)-2)) :=
    intervalIntegral.integral_const_mul _ _
  have hAgeBound :
      (∫ σ in t..s, R σ^((-1:ℝ)-2)) ≤ 1/(radiusCylinderChartRadius F C s t)^2 := by
    calc
      (∫ σ in t..s, R σ^((-1:ℝ)-2)) ≤
          2*(radiusCylinderChartRadius F C s t)^((-1:ℝ)-1)/(1-(-1:ℝ)) := hAge
      _ = 1/(radiusCylinderChartRadius F C s t)^2 := by
        have hPow2 : (radiusCylinderChartRadius F C s t)^((-1:ℝ)-1) =
            1/(radiusCylinderChartRadius F C s t)^2 := by
          rw [show (-1:ℝ)-1 = (-2:ℝ) by norm_num]
          calc
            radiusCylinderChartRadius F C s t ^ (-2:ℝ) =
                ((radiusCylinderChartRadius F C s t)^(2:ℝ))⁻¹ := Real.rpow_neg hr.le 2
            _ = ((radiusCylinderChartRadius F C s t)^(2:ℕ))⁻¹ :=
              congrArg (fun x : ℝ => x⁻¹) (Real.rpow_natCast _ 2)
            _ = 1/(radiusCylinderChartRadius F C s t)^2 :=
              (one_div _).symm
        rw [hPow2]
        norm_num
  have hNonnegative : 0 ≤ ∫ σ in t..s, vf σ*wf σ :=
    intervalIntegral.integral_nonneg hts (fun σ hσ => (hPointwise σ hσ).1)
  refine ⟨hNonnegative, ?_⟩
  change (∫ σ in t..s, vf σ*wf σ) ≤ 8*M/(radiusCylinderChartRadius F C s t)^2
  calc
    (∫ σ in t..s, vf σ*wf σ) ≤
        ∫ σ in t..s, (8*M)*R σ^((-1:ℝ)-2) := hCompare
    _ = (8*M)*(∫ σ in t..s, R σ^((-1:ℝ)-2)) := hScale
    _ ≤ (8*M)/(radiusCylinderChartRadius F C s t)^2 := by
      calc
        (8*M)*(∫ σ in t..s, R σ^((-1:ℝ)-2)) ≤
            (8*M)*(1/(radiusCylinderChartRadius F C s t)^2) :=
          mul_le_mul_of_nonneg_left hAgeBound (by positivity)
        _ = (8*M)/(radiusCylinderChartRadius F C s t)^2 := by ring

end ExtensionPrinciple.Proofs
