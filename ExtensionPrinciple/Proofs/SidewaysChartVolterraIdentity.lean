import ExtensionPrinciple.Proofs.SidewaysChartWaveIntegral
import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.SidewaysVolterraOperator

/-! The actual source sideways Volterra identity, latest TeX1110–1119.
Both integrations and the boundary trace law are proved source consequences. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_radiusCylinder_stopped_chart_volterra_identity
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ)
    {s t : ℝ} (hp : (s,t) ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) :
    radiusCylinderChartShiftedScalar F C c s t =
      radiusCylinderChartShiftedBoundary F C c s -
        (∫ σ in t..s, radiusCylinderChartRadialBoundary F C c σ) +
        sidewaysVolterraOperator
          (fun q => radiusCylinderChartWavePotential F C q.1 q.2)
          (fun q => radiusCylinderChartShiftedScalar F C c q.1 q.2) s t := by
  let T := radiusCylinderBoundaryTime F C U
  let B := radiusCylinderChartShiftedBoundary F C c
  let R := radiusCylinderChartRadialBoundary F C c
  let S := radiusCylinderChartShiftedScalarS F C c
  let P := radiusCylinderChartShiftedScalar F C c
  let V := radiusCylinderChartWavePotential F C
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hFields := source_radiusCylinder_stopped_chart_fields hSource hC hEnd hEndOff c
  have hFirst := source_radiusCylinder_stopped_chart_firstDerivatives_continuousOn
    hSource hC hEnd hEndOff c
  have hSegment : ∀ x ∈ Set.Icc t s, (x,t) ∈ sidewaysTimeTriangle T :=
    fun x hx => ⟨hp.1,hx.1,hx.2.trans hp.2.2⟩
  have hDiag : ∀ x ∈ Set.Icc t s, (x,x) ∈ sidewaysTimeTriangle T :=
    fun x hx => ⟨hp.1.trans hx.1,le_rfl,hx.2.trans hp.2.2⟩
  have hTop : ∀ x ∈ Set.Icc t s,
      x ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    fun x hx => (hStop.2 (x,x) (hDiag x hx)).2.1.1
  have hMap : ContinuousOn (fun x : ℝ => (x,t)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_const
  have hDiagMap : ContinuousOn (fun x : ℝ => (x,x)) (Set.Icc t s) :=
    continuousOn_id.prodMk continuousOn_id
  have hP := hFields.1.comp hMap hSegment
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
    have hCert := hStop.2 (x,t) (hSegment x ⟨hx.1.le,hx.2.le⟩)
    have hWithin := (radiusCylinder_chartShiftedScalar_partialDerivatives
      hSource hC c x t hCert.2.1 hCert.2.2.1).1
    have hPartial : HasDerivAt (fun x => P x t) (S x t) x := by
      apply hWithin.hasDerivAt
      apply Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
      intro y hy
      exact (hStop.2 (y,t) (hSegment y ⟨hy.1.le,hy.2.le⟩)).2.1
    have hBoundary := (radiusCylinder_chart_sideways_boundary hSource hC c
      (hTop x ⟨hx.1.le,hx.2.le⟩)).2.2
    have hBoundaryAt : HasDerivAt B (S x x+R x) x := by
      apply hBoundary.hasDerivAt
      apply Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
      intro y hy
      exact hTop y ⟨hy.1.le,hy.2.le⟩
    exact hPartial.sub hBoundaryAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hp.2.1 (hP.sub hB) hDeriv (hRhs.intervalIntegrable_of_Icc hp.2.1)
  have hStart : P t t = B t :=
    (radiusCylinder_chart_sideways_boundary hSource hC c (hTop t ⟨le_rfl,hp.2.1⟩)).1
  let J : ℝ → ℝ := fun x => ∫ z in t..x, V x z*P x z
  have hOnce : ∀ x ∈ Set.Icc t s, S x t-S x x = J x := by
    intro x hx
    have hOnce := source_radiusCylinder_stopped_chart_S_integral hSource hC hEnd hEndOff c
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
        rw [Set.uIcc_of_le hp.2.1] at hx
        change S x t-(S x x+R x) = J x-R x
        rw [← hOnce x hx]
        ring
      _ = _ := intervalIntegral.integral_sub
        (hJ.intervalIntegrable_of_Icc hp.2.1) (hR.intervalIntegrable_of_Icc hp.2.1)
  change (∫ x in t..s, S x t-(S x x+R x)) = (P s t-B s)-(P t t-B t) at hFTC
  rw [hIntegral,hStart] at hFTC
  change P s t = B s-(∫ x in t..s, R x)+
    sidewaysVolterraOperator (fun q => V q.1 q.2) (fun q => P q.1 q.2) s t
  linarith only [hFTC]

end ExtensionPrinciple.Proofs
