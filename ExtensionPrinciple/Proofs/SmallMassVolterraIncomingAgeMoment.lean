import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingWeightedKernel
import ExtensionPrinciple.Proofs.ClosedIntervalPositiveKernelDomination
import ExtensionPrinciple.Proofs.SmallMassWeakRadiusGrowth

/-! The actual incoming square-root age moment, latest TeX 1352–1366.
The source radius growth and positive-kernel comparison are applied on the
certified incoming interval; no age or kernel estimate is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem incoming_age_sqrt_point_bound
    {s σ rs r : ℝ} (hAge : 0 ≤ s-σ) (hrs : 0 ≤ rs)
    (hGrowth : rs+(s-σ)/2 ≤ r) :
    |Real.sqrt (s-σ)| ≤ Real.sqrt 2*r^((1:ℝ)/2) := by
  have hAgeRadius : s-σ ≤ 2*r := by nlinarith only [hrs,hGrowth]
  have hSqrt : Real.sqrt (s-σ) ≤ Real.sqrt 2*Real.sqrt r := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hAgeRadius
  have hSqrtPow : Real.sqrt r = r^((1:ℝ)/2) := by rw [Real.sqrt_eq_rpow]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt (s-σ) ≤ Real.sqrt 2*Real.sqrt r := hSqrt
    _ = Real.sqrt 2*r^((1:ℝ)/2) := by rw [hSqrtPow]

private theorem incoming_age_column_data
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
    t ≤ s ∧
      ContinuousOn (fun σ => radiusCylinderChartRadius F C σ t) (Set.Icc t s) ∧
      ContinuousOn (fun σ => radiusCylinderChartWavePotential F C σ t) (Set.Icc t s) ∧
      (∀ σ ∈ Set.Icc t s, 0 < radiusCylinderChartRadius F C σ t) ∧
      (∀ σ ∈ Set.Icc t s, 0 ≤ radiusCylinderChartWavePotential F C σ t) ∧
      (∀ σ ∈ Set.Icc t s,
        radiusCylinderChartRadius F C s t+(s-σ)/2 ≤ radiusCylinderChartRadius F C σ t) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let I := Set.Icc t s
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hts : t ≤ s := hChart.2.2
  have hMaps : Set.MapsTo (fun σ : ℝ => (σ,t)) I
      (smallMassVolterraRegion ui F C K b0) := by
    intro σ hσ
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      hσ ⟨le_rfl,hσ.1⟩).1
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 0
  have hCurve : ContinuousOn (fun σ : ℝ => (σ,t)) I :=
    continuousOn_id.prodMk continuousOn_const
  have hRadius := hFields.2.2.1.comp hCurve hMaps
  have hPotential := hFields.2.2.2.2.1.comp hCurve hMaps
  have hRcont : ContinuousOn (fun σ => radiusCylinderChartRadius F C σ t) I := by
    simpa only [Function.comp_def] using hRadius
  have hVcont : ContinuousOn (fun σ => radiusCylinderChartWavePotential F C σ t) I := by
    simpa only [Function.comp_def] using hPotential
  have hRpos : ∀ σ ∈ I, 0 < radiusCylinderChartRadius F C σ t := by
    intro σ hσ
    exact hb0.trans_le (hMaps hσ).2.2
  have hVnonneg : ∀ σ ∈ I, 0 ≤ radiusCylinderChartWavePotential F C σ t := by
    intro σ hσ
    exact (source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation (hMaps hσ)).1
  have hGrowth : ∀ σ ∈ I,
      radiusCylinderChartRadius F C s t+(s-σ)/2 ≤ radiusCylinderChartRadius F C σ t := by
    intro σ hσ
    exact source_radiusCylinder_small_observation_weak_radius_growth
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp hσ
  exact ⟨hts,hRcont,hVcont,hRpos,hVnonneg,hGrowth⟩

private theorem incoming_age_kernel_comparison
    {t s M : ℝ} {R V : ℝ → ℝ}
    (hts : t ≤ s) (hM : 0 ≤ M)
    (hRcont : ContinuousOn R (Set.Icc t s))
    (hVcont : ContinuousOn V (Set.Icc t s))
    (hRpos : ∀ σ ∈ Set.Icc t s, 0 < R σ)
    (hVnonneg : ∀ σ ∈ Set.Icc t s, 0 ≤ V σ)
    (hGrowth : ∀ σ ∈ Set.Icc t s, R s+(s-σ)/2 ≤ R σ)
    (hKernel : (∫ σ in t..s, V σ*(R σ)^((1:ℝ)/2)) ≤
      (8*M/(2-(1:ℝ)/2))*R s^((1:ℝ)/2-2)) :
    (∫ σ in t..s, V σ*Real.sqrt (s-σ)) ≤
      ((16:ℝ)/3)*Real.sqrt 2*M*R s^(-(3:ℝ)/2) := by
  let I := Set.Icc t s
  let f : ℝ → ℝ := fun σ => Real.sqrt (s-σ)
  let g : ℝ → ℝ := fun σ => (R σ)^((1:ℝ)/2)
  have hfcont : ContinuousOn f I := (continuousOn_const.sub continuousOn_id).sqrt
  have hgcont : ContinuousOn g I := by
    dsimp [g]
    exact hRcont.rpow_const (fun σ hσ => Or.inl (hRpos σ hσ).ne')
  have hPoint : ∀ σ ∈ I, |f σ| ≤ Real.sqrt 2*g σ := by
    intro σ hσ
    have hAge := sub_nonneg.mpr hσ.2
    have hrs : 0 ≤ R s := (hRpos s ⟨hσ.1.trans hσ.2,le_rfl⟩).le
    have hBound := incoming_age_sqrt_point_bound hAge hrs (hGrowth σ hσ)
    simpa only [g] using hBound
  have hComparison := closedInterval_positiveKernel_abs_integral_bound
    hts hVcont hfcont hgcont hVnonneg hPoint
  have hExponent : (1:ℝ)/2-2 = -(3:ℝ)/2 := by ring
  have hKernel' := hKernel
  rw [hExponent] at hKernel'
  calc
    (∫ σ in t..s, V σ*f σ) ≤ |∫ σ in t..s, V σ*f σ| := le_abs_self _
    _ ≤ Real.sqrt 2*(∫ σ in t..s, V σ*g σ) := hComparison
    _ ≤ Real.sqrt 2*((8*M/(2-(1:ℝ)/2))*R s^(-(3:ℝ)/2)) := by
      exact mul_le_mul_of_nonneg_left hKernel' (Real.sqrt_nonneg _)
    _ = ((16:ℝ)/3)*Real.sqrt 2*M*R s^(-(3:ℝ)/2) := by ring

theorem source_radiusCylinder_small_observation_incoming_age_moment_bound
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
    (∫ σ in t..s, radiusCylinderChartWavePotential F C σ t * Real.sqrt (s-σ)) ≤
      ((16:ℝ)/3)*Real.sqrt 2*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)*
        (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let I := Set.Icc t s
  let R : ℝ → ℝ := fun σ => radiusCylinderChartRadius F C σ t
  let V : ℝ → ℝ := fun σ => radiusCylinderChartWavePotential F C σ t
  have hM : 0 < M := mul_pos (by positivity) hMass
  rcases incoming_age_column_data hSource hC hGeometry hκ hK c hMass hBudget hδ
    hObservation hp with ⟨hts,hRcont,hVcont,hRpos,hVnonneg,hGrowth⟩
  have hKernel := source_radiusCylinder_small_observation_incoming_weighted_kernel_bound
    (q := (1:ℝ)/2) hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
    (by norm_num)
  have hResult := incoming_age_kernel_comparison (R := R) (V := V) (M := M)
    hts hM.le
    hRcont hVcont hRpos hVnonneg hGrowth hKernel
  simpa only [R,V,M] using hResult

end ExtensionPrinciple.Proofs
