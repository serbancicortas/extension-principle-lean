import ExtensionPrinciple.Proofs.SmallMassVolterraRegion
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-! Compactness of the literal entered Volterra region, latest TeX1261–1288.
The chart and radius are continuous only on their certified source domains;
no ambient extension or independent compactness premise is used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem smallMassVolterraRegion_isCompact
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) :
    IsCompact (smallMassVolterraRegion ui F C K b0) := by
  let T := radiusCylinderBoundaryTime F C C.a1
  let B : Set Point := Set.Icc 0 T ×ˢ Set.Icc (K*C.radius) T
  let S : Set Point := {p ∈ B | radiusCylinderChartAxisTime F C p.1 ≤ p.2}
  let Q : Set Point := {p ∈ S | p.2 ≤ p.1}
  have hBcompact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hGamma : ContinuousOn (fun p : Point => radiusCylinderChartAxisTime F C p.1) B :=
    (radiusCylinder_chartAxis_properties hSource hC).1.continuousOn.comp
      continuousOn_fst (fun p hp => hp.1)
  have hSclosed : IsClosed S :=
    hBcompact.isClosed.isClosed_le hGamma continuousOn_snd
  have hQclosed : IsClosed Q :=
    hSclosed.isClosed_le continuousOn_snd continuousOn_fst
  have hQcompact : IsCompact Q := hBcompact.of_isClosed_subset hQclosed
    (fun p hp => hp.1.1)
  have hChart : ∀ p ∈ Q,
      p ∈ radiusCylinderChartPoints (originalTriangle ui) F C := by
    intro p hp
    exact (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC p.1 p.2).mpr ⟨hp.1.1.1,hp.1.2,hp.2⟩
  have hInverseCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hOut : ContinuousOn
      (fun p : Point => radiusCylinderOutgoingTimeInverse F C p.1) Q :=
    hInverseCalc.1.2.continuousOn.comp continuousOn_fst
      (fun p hp => (hChart p hp).1)
  have hIn : ContinuousOn
      (fun p : Point => radiusCylinderIncomingTimeInverse F C p.2) Q :=
    hInverseCalc.2.2.continuousOn.comp continuousOn_snd
      (fun p hp => (hChart p hp).2.1)
  have hRadius : ContinuousOn
      (fun p : Point => radiusCylinderChartRadius F C p.1 p.2) Q := by
    change ContinuousOn ((fun p : Point => F.r p.1 p.2) ∘
      (fun p : Point => (radiusCylinderOutgoingTimeInverse F C p.1,
        radiusCylinderIncomingTimeInverse F C p.2))) Q
    exact hSource.2.1.1.comp (hOut.prodMk hIn)
      (fun p hp => ((radiusCylinder_chart_bijection hSource hC).2 p (hChart p hp)).1.1)
  have hCutClosed : IsClosed {p ∈ Q | b0 ≤ radiusCylinderChartRadius F C p.1 p.2} :=
    hQclosed.isClosed_le continuousOn_const hRadius
  have hCutCompact := hQcompact.of_isClosed_subset hCutClosed (fun p hp => hp.1)
  have hEqual : smallMassVolterraRegion ui F C K b0 =
      {p ∈ Q | b0 ≤ radiusCylinderChartRadius F C p.1 p.2} := by
    ext p
    constructor
    · intro hp
      have hc := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
        hSource hC p.1 p.2).mp hp.1
      exact ⟨⟨⟨⟨hc.1,⟨hp.2.1,hc.2.2.trans hc.1.2⟩⟩,hc.2.1⟩,hc.2.2⟩,hp.2.2⟩
    · intro hp
      exact ⟨hChart p hp.1,hp.1.1.1.2.1,hp.2⟩
  rw [hEqual]
  exact hCutCompact

end ExtensionPrinciple.Proofs
