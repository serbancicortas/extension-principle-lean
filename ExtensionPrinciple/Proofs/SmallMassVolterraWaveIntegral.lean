import ExtensionPrinciple.Proofs.SmallMassVolterraDerivativeContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.SidewaysChartWaveLaws

/-! Once-integrated mixed-wave law on the actual entered region,
latest TeX1320–1373. Source regularity and region invariance produce all
integration and derivative conditions on the certified source segment. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_smallMassVolterraRegion_S_integral
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (c : ℝ)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    radiusCylinderChartShiftedScalarS F C c s t =
      radiusCylinderChartShiftedScalarS F C c s s +
        ∫ z in t..s, radiusCylinderChartWavePotential F C s z *
          radiusCylinderChartShiftedScalar F C c s z := by
  have hts := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1).2.2
  have hFields := source_smallMassVolterraRegion_fields_continuousOn (K := K) hSource hC hb0 c
  have hFirst := source_smallMassVolterraRegion_firstDerivatives_continuousOn (K := K) hSource hC hb0 c
  have hSegment : ∀ z ∈ Set.Icc t s,
      (s,z) ∈ smallMassVolterraRegion ui F C K b0 := by
    intro z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      ⟨((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1).2.2,le_rfl⟩ hz).1
  have hMap : ContinuousOn (fun z : ℝ => (s,z)) (Set.Icc t s) :=
    continuousOn_const.prodMk continuousOn_id
  have hf := hFirst.1.comp hMap hSegment
  have hV := hFields.2.2.2.2.1.comp hMap hSegment
  have hPsi := hFields.2.2.2.1.comp hMap hSegment
  have hRhs := hV.neg.mul hPsi
  have hDeriv : ∀ z ∈ Set.Ioo t s,
      HasDerivAt (fun z => radiusCylinderChartShiftedScalarS F C c s z)
        (-radiusCylinderChartWavePotential F C s z *
          radiusCylinderChartShiftedScalar F C c s z) z := by
    intro z hz
    have hCert := hSegment z ⟨hz.1.le,hz.2.le⟩
    have hWithin := (radiusCylinder_chartShiftedScalar_mixedDerivatives
      hSource hC c s z hCert.1 (hFields.2.1 (s,z) hCert)).1
    apply hWithin.hasDerivAt
    apply Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2)
    intro y hy
    exact (hSegment y ⟨hy.1.le,hy.2.le⟩).1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hts hf hDeriv (hRhs.intervalIntegrable_of_Icc hts)
  have hEq :
      -(∫ z in t..s, radiusCylinderChartWavePotential F C s z *
        radiusCylinderChartShiftedScalar F C c s z) =
      radiusCylinderChartShiftedScalarS F C c s s-
        radiusCylinderChartShiftedScalarS F C c s t := by
    simpa only [neg_mul,intervalIntegral.integral_neg,Function.comp_apply] using hFTC
  linarith only [hEq]

end ExtensionPrinciple.Proofs
