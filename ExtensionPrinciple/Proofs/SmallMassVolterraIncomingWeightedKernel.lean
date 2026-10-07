import ExtensionPrinciple.Proofs.SmallMassVolterraColumnPower
import ExtensionPrinciple.Proofs.SmallMassWeakPotential

/-! Actual incoming weighted kernel tails, latest TeX1352–1366.
All source-column continuity, positive radius, and lapse bounds are produced internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem incomingColumn_regular
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    ContinuousOn (fun σ => radiusCylinderChartRadius F C σ t) (Set.Icc t s) ∧
      ContinuousOn (fun σ => radiusCylinderChartWavePotential F C σ t) (Set.Icc t s) ∧
      ∀ σ ∈ Set.Icc t s, 0 < radiusCylinderChartRadius F C σ t := by
  have hMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) (Set.Icc t s)
      (smallMassVolterraRegion ui F C K b0) := by
    intro σ hσ
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      hσ ⟨le_rfl,hσ.1⟩).1
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 0
  have hCurve : ContinuousOn (fun σ : ℝ => (σ,t)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_const
  have hRadius := hFields.2.2.1.comp hCurve hMaps
  have hPotential := hFields.2.2.2.2.1.comp hCurve hMaps
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_def] using hRadius
  · simpa only [Function.comp_def] using hPotential
  · intro σ hσ
    exact hb0.trans_le (hMaps hσ).2.2

private theorem incomingPoint_potential_bound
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
    radiusCylinderChartWavePotential F C s t ≤
      4*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/
        (radiusCylinderChartRadius F C s t)^3 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hr : 0 < radiusCylinderChartRadius F C s t :=
    (mul_pos (by norm_num : (0:ℝ)<32) hM).trans_le hp.2.2
  have hPotential := (source_radiusCylinder_small_observation_weak_potential_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp).2
  have hRates := source_radiusCylinder_small_observation_weak_chart_rates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp.1
    (hp.2.1.trans ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC s t).mp hp.1).2.2) hp.2.2
  have hMul : 4*M*radiusCylinderIncomingRate F C
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t) ≤ 4*M := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hRates.2.2.2.2.2
        (mul_nonneg (by norm_num : (0:ℝ)≤4) hM.le))
  exact hPotential.trans
    (div_le_div_of_nonneg_right hMul (pow_nonneg hr.le 3))

private theorem incomingWeighted_integral_comparison
    {t s M q : ℝ} {R V : ℝ → ℝ}
    (hts : t ≤ s) (hM : 0 ≤ M)
    (hRcont : ContinuousOn R (Set.Icc t s))
    (hVcont : ContinuousOn V (Set.Icc t s))
    (hRpos : ∀ σ ∈ Set.Icc t s, 0 < R σ)
    (hVbound : ∀ σ ∈ Set.Icc t s, V σ ≤ 4*M/(R σ)^3)
    (hTail : (∫ σ in t..s, R σ^(q-3)) ≤ 2*(R s)^(q-2)/(2-q)) :
    (∫ σ in t..s, V σ*(R σ)^q) ≤ (8*M/(2-q))*(R s)^(q-2) := by
  have hPowerCont : ContinuousOn (fun σ => (R σ)^q) (Set.Icc t s) :=
    hRcont.rpow_const (fun σ hσ => Or.inl (hRpos σ hσ).ne')
  have hTailCont : ContinuousOn (fun σ => (R σ)^(q-3)) (Set.Icc t s) :=
    hRcont.rpow_const (fun σ hσ => Or.inl (hRpos σ hσ).ne')
  have hPoint : ∀ σ ∈ Set.Icc t s, V σ*(R σ)^q ≤ 4*M*(R σ)^(q-3) := by
    intro σ hσ
    have hPower : (R σ)^q/(R σ)^3 = (R σ)^(q-3) := by
      rw [← Real.rpow_natCast (R σ) 3, ← Real.rpow_sub (hRpos σ hσ)]
      norm_num
    calc
      V σ*(R σ)^q ≤ (4*M/(R σ)^3)*(R σ)^q :=
        mul_le_mul_of_nonneg_right (hVbound σ hσ) (Real.rpow_nonneg (hRpos σ hσ).le q)
      _ = 4*M*((R σ)^q/(R σ)^3) := by ring
      _ = 4*M*(R σ)^(q-3) := by rw [hPower]
  have hWeightedInt : IntervalIntegrable (fun σ => V σ*(R σ)^q) volume t s :=
    (hVcont.mul hPowerCont).intervalIntegrable_of_Icc hts
  have hScaledInt : IntervalIntegrable (fun σ => (4*M)*(R σ)^(q-3)) volume t s :=
    ((continuousOn_const (c := 4*M)).mul hTailCont).intervalIntegrable_of_Icc hts
  have hCompare : (∫ σ in t..s, V σ*(R σ)^q) ≤
      (∫ σ in t..s, (4*M)*(R σ)^(q-3)) :=
    intervalIntegral.integral_mono_on hts hWeightedInt hScaledInt hPoint
  rw [intervalIntegral.integral_const_mul] at hCompare
  calc
    (∫ σ in t..s, V σ*(R σ)^q) ≤ 4*M*(∫ σ in t..s, (R σ)^(q-3)) := hCompare
    _ ≤ 4*M*(2*(R s)^(q-2)/(2-q)) :=
      mul_le_mul_of_nonneg_left hTail (mul_nonneg (by norm_num) hM)
    _ = (8*M/(2-q))*(R s)^(q-2) := by ring

theorem source_radiusCylinder_small_observation_incoming_weighted_kernel_bound
    {ui κ K δ s t q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
    (hq : q < 2) :
    (∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*
      (radiusCylinderChartRadius F C σ t)^q) ≤
      (8*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/(2-q))*
        (radiusCylinderChartRadius F C s t)^(q-2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < 32*M := mul_pos (by norm_num) hM
  have hts : t ≤ s := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1).2.2
  have hRegular := incomingColumn_regular hSource hC hK hb0 hp
  have hVbound : ∀ σ ∈ Set.Icc t s, radiusCylinderChartWavePotential F C σ t ≤
      4*M/(radiusCylinderChartRadius F C σ t)^3 := by
    intro σ hσ
    have hCert := (smallMassVolterraRegion_integration_points hSource hC hK hp
      hσ ⟨le_rfl,hσ.1⟩).1
    exact incomingPoint_potential_bound hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation hCert
  have hTail := source_radiusCylinder_small_observation_column_power_bound
    (q := q-1) hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
    (by linarith only [hq])
  have hExp : q-1-2 = q-3 := by ring
  have hOut : q-1-1 = q-2 := by ring
  have hDen : 1-(q-1) = 2-q := by ring
  rw [hExp,hOut,hDen] at hTail
  exact incomingWeighted_integral_comparison hts hM.le
    hRegular.1 hRegular.2.1 hRegular.2.2 hVbound hTail

end ExtensionPrinciple.Proofs
