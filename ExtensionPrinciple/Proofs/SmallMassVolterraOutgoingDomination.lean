import ExtensionPrinciple.Proofs.SmallMassVolterraRadialIntegral
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.ClosedIntervalPositiveKernelDomination

/-! Shared conditional comparison for the original outgoing derivative
integrals, latest TeX1367–1373. Concrete source consumers must prove the test
function continuity and pointwise bound on the actual region; these are not
additional source theorem premises. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem outgoingDomination_row_regular
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    {f : Point → ℝ}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0)
    (hf : ContinuousOn f (smallMassVolterraRegion ui F C K b0))
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    (∀ z ∈ Set.Icc t s, (s,z) ∈ smallMassVolterraRegion ui F C K b0) ∧
    ContinuousOn (fun z : ℝ => radiusCylinderChartRadius F C s z) (Set.Icc t s) ∧
    ContinuousOn (fun z : ℝ => radiusCylinderChartWavePotential F C s z) (Set.Icc t s) ∧
    ContinuousOn (fun z : ℝ => f (s,z)) (Set.Icc t s) ∧
    (∀ z ∈ Set.Icc t s, 0 < radiusCylinderChartRadius F C s z) := by
  have hts : t ≤ s := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1).2.2
  have hs : s ∈ Set.Icc t s := ⟨hts,le_rfl⟩
  have hMaps : Set.MapsTo (fun z : ℝ => (s,z)) (Set.Icc t s)
      (smallMassVolterraRegion ui F C K b0) := by
    intro z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      hs hz).1
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 0
  have hCurve : ContinuousOn (fun z : ℝ => (s,z)) (Set.Icc t s) :=
    continuousOn_const.prodMk continuousOn_id
  have hR := hFields.2.2.1.comp hCurve hMaps
  have hV := hFields.2.2.2.2.1.comp hCurve hMaps
  have hfRow := hf.comp hCurve hMaps
  have hPositive : ∀ z ∈ Set.Icc t s, 0 < radiusCylinderChartRadius F C s z := by
    intro z hz
    exact hb0.trans_le (hMaps hz).2.2
  refine ⟨hMaps, ?_, ?_, ?_, hPositive⟩
  · simpa only [Function.comp_def] using hR
  · simpa only [Function.comp_def] using hV
  · simpa only [Function.comp_def] using hfRow

private theorem outgoingDomination_row_comparison
    {t s N q B : ℝ} {R V f : ℝ → ℝ} (hts : t ≤ s) (hN : 0 ≤ N)
    (hR : ContinuousOn R (Set.Icc t s))
    (hV : ContinuousOn V (Set.Icc t s))
    (hf : ContinuousOn f (Set.Icc t s))
    (hRpos : ∀ z ∈ Set.Icc t s, 0 < R z)
    (hVnonneg : ∀ z ∈ Set.Icc t s, 0 ≤ V z)
    (hPoint : ∀ z ∈ Set.Icc t s, |f z| ≤ N*(R z)^q)
    (hKernel : (∫ z in t..s, V z*(R z)^q) ≤ B) :
    |∫ z in t..s, V z*f z| ≤ N*B := by
  have hg : ContinuousOn (fun z : ℝ => (R z)^q) (Set.Icc t s) :=
    hR.rpow_const (fun z hz => Or.inl (hRpos z hz).ne')
  have hCompare := closedInterval_positiveKernel_abs_integral_bound
    hts hV hf hg hVnonneg hPoint
  exact hCompare.trans (mul_le_mul_of_nonneg_left hKernel hN)

theorem source_smallMassVolterraRegion_outgoing_weighted_domination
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
    |∫ z in t..s, radiusCylinderChartWavePotential F C s z*f (s,z)| ≤
      N*((4*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/(2-q))*
        (radiusCylinderChartRadius F C s t)^(q-2)) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < 32*M := mul_pos (by norm_num) hM
  have hts : t ≤ s := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1).2.2
  rcases outgoingDomination_row_regular hSource hC hK hb0 hf hp with
    ⟨hMaps,hR,hV,hfRow,hRpos⟩
  have hVnonneg : ∀ z ∈ Set.Icc t s, 0 ≤ radiusCylinderChartWavePotential F C s z := by
    intro z hz
    exact (source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation (hMaps z hz)).1
  have hPoint : ∀ z ∈ Set.Icc t s,
      |f (s,z)| ≤ N*(radiusCylinderChartRadius F C s z)^q :=
    fun z hz => hBound (s,z) (hMaps z hz)
  have hKernel := source_radiusCylinder_small_observation_radial_volterra_bound
    (q := q) hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
    ⟨hts,le_rfl⟩ hq
  exact outgoingDomination_row_comparison hts hN hR hV hfRow hRpos
    hVnonneg hPoint hKernel

end ExtensionPrinciple.Proofs
