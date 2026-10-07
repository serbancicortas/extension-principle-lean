import ExtensionPrinciple.Proofs.SmallMassVolterraDerivativeContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.SidewaysChartWaveLaws

/-! The original incoming derivative integral equation on the entered
region, latest TeX1342–1351. It is integrated from the source wave law;
no inequality for the remainder is differentiated. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_smallMassVolterraRegion_T_integral
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (c : ℝ)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    radiusCylinderChartShiftedScalarT F C c s t =
      radiusCylinderChartShiftedScalarT F C c t t -
        ∫ σ in t..s, radiusCylinderChartWavePotential F C σ t *
          radiusCylinderChartShiftedScalar F C c σ t := by
  have hts := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1).2.2
  have hFields := source_smallMassVolterraRegion_fields_continuousOn (K := K) hSource hC hb0 c
  have hFirst := source_smallMassVolterraRegion_firstDerivatives_continuousOn (K := K) hSource hC hb0 c
  have hSegment : ∀ z ∈ Set.Icc t s,
      (z,t) ∈ smallMassVolterraRegion ui F C K b0 := by
    intro z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hz ⟨le_rfl,hz.1⟩).1
  have hMap : ContinuousOn (fun z : ℝ => (z,t)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_const
  have hf := hFirst.2.comp hMap hSegment
  have hV := hFields.2.2.2.2.1.comp hMap hSegment
  have hPsi := hFields.2.2.2.1.comp hMap hSegment
  have hRhs := hV.neg.mul hPsi
  have hDeriv : ∀ z ∈ Set.Ioo t s,
      HasDerivAt (fun z => radiusCylinderChartShiftedScalarT F C c z t)
        (-radiusCylinderChartWavePotential F C z t *
          radiusCylinderChartShiftedScalar F C c z t) z := by
    intro z hz
    have hCert := hSegment z ⟨hz.1.le,hz.2.le⟩
    have hWithin := (radiusCylinder_chartShiftedScalar_mixedDerivatives
      hSource hC c z t hCert.1 (hFields.2.1 (z,t) hCert)).2
    apply hWithin.hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2)
    intro y hy
    exact (hSegment y ⟨hy.1.le,hy.2.le⟩).1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hts hf hDeriv (hRhs.intervalIntegrable_of_Icc hts)
  have hEq :
      -(∫ z in t..s, radiusCylinderChartWavePotential F C z t *
        radiusCylinderChartShiftedScalar F C c z t) =
      radiusCylinderChartShiftedScalarT F C c s t-
        radiusCylinderChartShiftedScalarT F C c t t := by
    simpa only [neg_mul,intervalIntegral.integral_neg,Function.comp_apply] using hFTC
  linarith only [hEq]

end ExtensionPrinciple.Proofs
