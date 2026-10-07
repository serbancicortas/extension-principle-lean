import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingWeightedKernel
import ExtensionPrinciple.Proofs.ClosedIntervalPositiveKernelDomination

/-! Shared conditional comparison for the original incoming derivative integrals,
latest TeX1352–1366. Each concrete source consumer must prove the test-function
continuity and pointwise bound; these never become frozen theorem premises. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem incomingDomination_column_regular
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    {f : Point → ℝ}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0)
    (hf : ContinuousOn f (smallMassVolterraRegion ui F C K b0))
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    (∀ σ ∈ Set.Icc t s, (σ,t) ∈ smallMassVolterraRegion ui F C K b0) ∧
    ContinuousOn (fun σ : ℝ => radiusCylinderChartRadius F C σ t) (Set.Icc t s) ∧
    ContinuousOn (fun σ : ℝ => radiusCylinderChartWavePotential F C σ t) (Set.Icc t s) ∧
    ContinuousOn (fun σ : ℝ => f (σ,t)) (Set.Icc t s) ∧
    (∀ σ ∈ Set.Icc t s, 0 < radiusCylinderChartRadius F C σ t) := by
  have hMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) (Set.Icc t s)
      (smallMassVolterraRegion ui F C K b0) := by
    intro σ hσ
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      hσ ⟨le_rfl,hσ.1⟩).1
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 0
  have hCurve : ContinuousOn (fun σ : ℝ => (σ,t)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_const
  have hR := hFields.2.2.1.comp hCurve hMaps
  have hV := hFields.2.2.2.2.1.comp hCurve hMaps
  have hfColumn := hf.comp hCurve hMaps
  have hPositive : ∀ σ ∈ Set.Icc t s, 0 < radiusCylinderChartRadius F C σ t := by
    intro σ hσ
    exact hb0.trans_le (hMaps hσ).2.2
  refine ⟨hMaps, ?_, ?_, ?_, hPositive⟩
  · simpa only [Function.comp_def] using hR
  · simpa only [Function.comp_def] using hV
  · simpa only [Function.comp_def] using hfColumn

private theorem incomingDomination_column_comparison
    {t s N q B : ℝ} {R V f : ℝ → ℝ} (hts : t ≤ s) (hN : 0 ≤ N)
    (hR : ContinuousOn R (Set.Icc t s))
    (hV : ContinuousOn V (Set.Icc t s))
    (hf : ContinuousOn f (Set.Icc t s))
    (hRpos : ∀ σ ∈ Set.Icc t s, 0 < R σ)
    (hVnonneg : ∀ σ ∈ Set.Icc t s, 0 ≤ V σ)
    (hPoint : ∀ σ ∈ Set.Icc t s, |f σ| ≤ N*(R σ)^q)
    (hKernel : (∫ σ in t..s, V σ*(R σ)^q) ≤ B) :
    |∫ σ in t..s, V σ*f σ| ≤ N*B := by
  have hg : ContinuousOn (fun σ : ℝ => (R σ)^q) (Set.Icc t s) :=
    hR.rpow_const (fun σ hσ => Or.inl (hRpos σ hσ).ne')
  have hCompare := closedInterval_positiveKernel_abs_integral_bound
    hts hV hf hg hVnonneg hPoint
  exact hCompare.trans (mul_le_mul_of_nonneg_left hKernel hN)

theorem source_smallMassVolterraRegion_incoming_weighted_domination
    {ui κ K δ s t q N : ℝ} {f : Point → ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
    (hq : q < 2) (hN : 0 ≤ N)
    (hf : ContinuousOn f (smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))))
    (hBound : ∀ p ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)),
      |f p| ≤ N*(radiusCylinderChartRadius F C p.1 p.2)^q) :
    |∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*f (σ,t)| ≤
      N*((8*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/(2-q))*
        (radiusCylinderChartRadius F C s t)^(q-2)) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < 32*M := mul_pos (by norm_num) hM
  have hts : t ≤ s := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1).2.2
  rcases incomingDomination_column_regular hSource hC hK hb0 hf hp with
    ⟨hMaps,hR,hV,hfColumn,hRpos⟩
  have hVnonneg : ∀ σ ∈ Set.Icc t s, 0 ≤ radiusCylinderChartWavePotential F C σ t := by
    intro σ hσ
    exact (source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation (hMaps σ hσ)).1
  have hPoint : ∀ σ ∈ Set.Icc t s,
      |f (σ,t)| ≤ N*(radiusCylinderChartRadius F C σ t)^q :=
    fun σ hσ => hBound (σ,t) (hMaps σ hσ)
  have hKernel := source_radiusCylinder_small_observation_incoming_weighted_kernel_bound
    (q := q) hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hq
  exact incomingDomination_column_comparison hts hN hR hV hfColumn hRpos
    hVnonneg hPoint hKernel

end ExtensionPrinciple.Proofs
