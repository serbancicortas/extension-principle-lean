import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.SmallMassVolterraRadialIntegral
import ExtensionPrinciple.Proofs.SmallMassWeakPotential
import ExtensionPrinciple.Proofs.ClosedRegionContinuousExtension

/-! Outgoing Volterra estimate for the constructed source resolvent, latest
TeX1313–1319.  The radial kernel estimate, positivity, continuity, and all
interval integrability are derived on the actual compact source region. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The outgoing resolvent integral is bounded by twice the radial kernel
integral, using the proved `1 ≤ W ≤ 2` source resolvent bounds. -/
theorem source_radiusCylinder_small_observation_outgoing_resolvent_bound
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
    0 ≤ (∫ z in t..s,
      radiusCylinderChartWavePotential F C s z *
        closedRegionContinuousExtension
          (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
          (smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
            hMass hBudget hδ hObservation) (s,z)) ∧
    (∫ z in t..s,
      radiusCylinderChartWavePotential F C s z *
        closedRegionContinuousExtension
          (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
          (smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
            hMass hBudget hδ hObservation) (s,z)) ≤
      4*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/
        (radiusCylinderChartRadius F C s t)^2 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We : C(Point,ℝ) := closedRegionContinuousExtension hClosed W
  let V : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2
  let vf : ℝ → ℝ := fun z => V (s,z)
  let wf : ℝ → ℝ := fun z => We (s,z)
  let I := Set.Icc t s
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hChart :=
    (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  rcases hFields with ⟨_hInverseCont,_hOff,_hRadius,_hShift,hVRegion,_hOutgoing,_hIncoming⟩
  have hPoints : ∀ z ∈ I, (s,z) ∈ S := by
    intro z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      ⟨hts,le_rfl⟩ hz).1
  have hCurve : ContinuousOn (fun z : ℝ => (s,z)) I :=
    continuousOn_const.prodMk continuousOn_id
  have hMaps : Set.MapsTo (fun z : ℝ => (s,z)) I S := hPoints
  have hVContinuous : ContinuousOn vf I := by
    change ContinuousOn (fun z : ℝ =>
      radiusCylinderChartWavePotential F C (s,z).1 (s,z).2) I
    exact hVRegion.comp hCurve hMaps
  have hWContinuous : ContinuousOn wf I := by
    exact We.continuous.comp_continuousOn hCurve
  have hIntegrandContinuous : ContinuousOn (fun z => vf z*wf z) I :=
    hVContinuous.mul hWContinuous
  have hTwiceVContinuous : ContinuousOn (fun z => (2:ℝ)*vf z) I :=
    continuousOn_const.mul hVContinuous
  have hIntegrandInterval : IntervalIntegrable (fun z => vf z*wf z) volume t s :=
    hIntegrandContinuous.intervalIntegrable_of_Icc hts
  have hTwiceVInterval : IntervalIntegrable (fun z => (2:ℝ)*vf z) volume t s :=
    hTwiceVContinuous.intervalIntegrable_of_Icc hts
  have hSpec := smallMassVolterraUnitResolvent_spec hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  change W = ContinuousMap.const _ 1 +
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W ∧
    (∀ p, 1 ≤ W p ∧ W p ≤ 2) ∧
    (∀ W' : C(S,ℝ), W' = ContinuousMap.const _ 1 +
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 0 W' → W' = W) at hSpec
  have hWBounds : ∀ z ∈ I, 1 ≤ wf z ∧ wf z ≤ 2 := by
    intro z hz
    have hExt := closedRegionContinuousExtension_apply_eq hClosed W (s,z) (hPoints z hz)
    change 1 ≤ We (s,z) ∧ We (s,z) ≤ 2
    rw [hExt]
    exact hSpec.2.1 ⟨(s,z),hPoints z hz⟩
  have hVNonneg : ∀ z ∈ I, 0 ≤ vf z := by
    intro z hz
    change 0 ≤ radiusCylinderChartWavePotential F C s z
    exact (source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
      (hPoints z hz)).1
  have hPointwise : ∀ z ∈ I, 0 ≤ vf z*wf z ∧ vf z*wf z ≤ 2*vf z := by
    intro z hz
    have hW := hWBounds z hz
    have hV := hVNonneg z hz
    refine ⟨mul_nonneg hV (le_trans (by norm_num) hW.1), ?_⟩
    calc
      vf z*wf z ≤ vf z*2 := mul_le_mul_of_nonneg_left hW.2 hV
      _ = 2*vf z := by ring
  have hNonnegative : 0 ≤ ∫ z in t..s, vf z*wf z :=
    intervalIntegral.integral_nonneg hts (fun z hz => (hPointwise z hz).1)
  have hCompare := intervalIntegral.integral_mono_on hts
    hIntegrandInterval hTwiceVInterval (fun z hz => (hPointwise z hz).2)
  have hScale :
      (∫ z in t..s, (2:ℝ)*vf z) = 2*(∫ z in t..s, vf z) :=
    intervalIntegral.integral_const_mul _ _
  have hRadial := source_radiusCylinder_small_observation_radial_volterra_bound
    (q := 0) hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
    ⟨hts,le_rfl⟩ (by norm_num : (0:ℝ) < 2)
  have hr : 0 < radiusCylinderChartRadius F C s t :=
    lt_of_lt_of_le hb0 hp.2.2
  have hRpow : (radiusCylinderChartRadius F C s t)^(-(2:ℝ)) =
      1/(radiusCylinderChartRadius F C s t)^2 := by
    calc
      (radiusCylinderChartRadius F C s t)^(-(2:ℝ)) =
          ((radiusCylinderChartRadius F C s t)^(2:ℝ))⁻¹ :=
        Real.rpow_neg hr.le 2
      _ = ((radiusCylinderChartRadius F C s t)^(2:ℕ))⁻¹ :=
        congrArg (fun x : ℝ => x⁻¹) (Real.rpow_natCast _ 2)
      _ = 1/(radiusCylinderChartRadius F C s t)^2 := (one_div _).symm
  have hRadialSimple :
      (∫ z in t..s, radiusCylinderChartWavePotential F C s z) ≤
        2*M/(radiusCylinderChartRadius F C s t)^2 := by
    have hRaw :
        (∫ z in t..s, radiusCylinderChartWavePotential F C s z) ≤
          (4*M/(2-(0:ℝ))) *
            (radiusCylinderChartRadius F C s t)^((0:ℝ)-2) := by
      simpa only [Real.rpow_zero, mul_one] using hRadial
    rw [sub_zero, zero_sub, hRpow] at hRaw
    have hCoeff : (4*M/(2:ℝ)) = 2*M := by ring
    rw [hCoeff] at hRaw
    have hEq : 2*M*(1/(radiusCylinderChartRadius F C s t)^2) =
        2*M/(radiusCylinderChartRadius F C s t)^2 := by ring
    simpa only [hEq] using hRaw
  refine ⟨hNonnegative, ?_⟩
  change (∫ z in t..s, vf z*wf z) ≤
    4*M/(radiusCylinderChartRadius F C s t)^2
  calc
    (∫ z in t..s, vf z*wf z) ≤ ∫ z in t..s, (2:ℝ)*vf z := hCompare
    _ = 2*(∫ z in t..s, vf z) := hScale
    _ ≤ 2*(2*M/(radiusCylinderChartRadius F C s t)^2) :=
      mul_le_mul_of_nonneg_left hRadialSimple (by norm_num)
    _ = 4*M/(radiusCylinderChartRadius F C s t)^2 := by ring

end ExtensionPrinciple.Proofs
