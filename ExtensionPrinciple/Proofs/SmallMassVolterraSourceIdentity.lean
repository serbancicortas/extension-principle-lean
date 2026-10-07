import ExtensionPrinciple.Proofs.SmallMassVolterraWaveIntegral
import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.SidewaysVolterraOperator

/-! Actual entered-region source Volterra equation used in latest
TeX1320–1373. All source points of both integrations are certified internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_smallMassVolterraRegion_volterra_identity
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (c : ℝ)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    radiusCylinderChartShiftedScalar F C c s t =
      radiusCylinderChartShiftedBoundary F C c s -
        (∫ σ in t..s, radiusCylinderChartRadialBoundary F C c σ) +
        sidewaysVolterraOperator
          (fun q => radiusCylinderChartWavePotential F C q.1 q.2)
          (fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2) s t := by
  have hts := ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1).2.2
  let B := radiusCylinderChartShiftedBoundary F C c
  let R := radiusCylinderChartRadialBoundary F C c
  let S := radiusCylinderChartShiftedScalarS F C c
  let P := radiusCylinderChartShiftedScalar F C c
  let V := radiusCylinderChartWavePotential F C
  have hFields := source_smallMassVolterraRegion_fields_continuousOn (K := K) hSource hC hb0 c
  have hFirst := source_smallMassVolterraRegion_firstDerivatives_continuousOn (K := K) hSource hC hb0 c
  have hSegment : ∀ x ∈ Set.Icc t s, (x,t) ∈ smallMassVolterraRegion ui F C K b0 := by
    intro x hx
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hx ⟨le_rfl,hx.1⟩).1
  have hDiag : ∀ x ∈ Set.Icc t s, (x,x) ∈ smallMassVolterraRegion ui F C K b0 := by
    intro x hx
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hx ⟨hx.1,le_rfl⟩).1
  have hTop : ∀ x ∈ Set.Icc t s,
      x ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    fun x hx => (hDiag x hx).1.1
  have hMap : ContinuousOn (fun x : ℝ => (x,t)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_const
  have hDiagMap : ContinuousOn (fun x : ℝ => (x,x)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_id
  have hP := hFields.2.2.2.1.comp hMap hSegment
  have hS := hFirst.1.comp hMap hSegment
  have hSDiag := hFirst.1.comp hDiagMap hDiag
  have hR : ContinuousOn R (Set.Icc t s) := by
    apply (hFirst.2.comp hDiagMap hDiag).congr
    intro x hx
    exact (radiusCylinder_chart_sideways_boundary hSource hC c (hTop x hx)).2.1.symm
  have hB : ContinuousOn B (Set.Icc t s) := by
    intro x hx
    exact ((radiusCylinder_chart_sideways_boundary hSource hC c (hTop x hx)).2.2.mono
      (fun y hy => hTop y hy)).continuousWithinAt
  have hRhs : ContinuousOn (fun x => S x t-(S x x+R x)) (Set.Icc t s) :=
    hS.sub (hSDiag.add hR)
  have hDeriv : ∀ x ∈ Set.Ioo t s,
      HasDerivAt (fun x => P x t-B x) (S x t-(S x x+R x)) x := by
    intro x hx
    have hCert := hSegment x ⟨hx.1.le,hx.2.le⟩
    have hWithin := (radiusCylinder_chartShiftedScalar_partialDerivatives
      hSource hC c x t hCert.1 (hFields.2.1 (x,t) hCert)).1
    have hPartial : HasDerivAt (fun x => P x t) (S x t) x := by
      apply hWithin.hasDerivAt
      apply Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
      intro y hy
      exact (hSegment y ⟨hy.1.le,hy.2.le⟩).1
    have hBoundary := (radiusCylinder_chart_sideways_boundary hSource hC c
      (hTop x ⟨hx.1.le,hx.2.le⟩)).2.2
    have hBoundaryAt : HasDerivAt B (S x x+R x) x := by
      apply hBoundary.hasDerivAt
      apply Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
      intro y hy
      exact hTop y ⟨hy.1.le,hy.2.le⟩
    exact hPartial.sub hBoundaryAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hts (hP.sub hB) hDeriv (hRhs.intervalIntegrable_of_Icc hts)
  have hStart : P t t = B t :=
    (radiusCylinder_chart_sideways_boundary hSource hC c (hTop t ⟨le_rfl,hts⟩)).1
  let J : ℝ → ℝ := fun x => ∫ z in t..x, V x z*P x z
  have hOnce : ∀ x ∈ Set.Icc t s, S x t-S x x = J x := by
    intro x hx
    have hOnce := source_smallMassVolterraRegion_S_integral hSource hC hK hb0 c
      (hSegment x hx)
    change S x t = S x x+J x at hOnce
    linarith only [hOnce]
  have hJ : ContinuousOn J (Set.Icc t s) := by
    apply (hS.sub hSDiag).congr
    intro x hx
    exact (hOnce x hx).symm
  have hIntegral : (∫ x in t..s, S x t-(S x x+R x)) =
      sidewaysVolterraOperator (fun q => V q.1 q.2) (fun q => P q.1 q.2) s t -
        ∫ x in t..s, R x := by
    calc
      _ = ∫ x in t..s, J x-R x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hts] at hx
        change S x t-(S x x+R x) = J x-R x
        rw [← hOnce x hx]
        ring
      _ = _ := intervalIntegral.integral_sub
        (hJ.intervalIntegrable_of_Icc hts) (hR.intervalIntegrable_of_Icc hts)
  change (∫ x in t..s, S x t-(S x x+R x)) = (P s t-B s)-(P t t-B t) at hFTC
  rw [hIntegral,hStart] at hFTC
  change P s t = B s-(∫ x in t..s, R x)+
    sidewaysVolterraOperator (fun q => V q.1 q.2) (fun q => P q.1 q.2) s t
  linarith only [hFTC]

end ExtensionPrinciple.Proofs
