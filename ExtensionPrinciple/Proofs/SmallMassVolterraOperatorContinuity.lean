import ExtensionPrinciple.Proofs.ClosedRegionVolterraContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraCompact
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance

/-! Literal source-kernel Volterra continuity, latest TeX1261–1288.
Closedness, interval order, invariance, and kernel continuity are all
produced from the certified chart. Only the ordinary input function is varied. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassVolterraOperator_continuousOn
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0)
    {f : Point → ℝ}
    (hf : ContinuousOn f (smallMassVolterraRegion ui F C K b0)) :
    ContinuousOn (fun p : Point => sidewaysVolterraOperator
      (fun q : Point => radiusCylinderChartWavePotential F C q.1 q.2)
      f p.1 p.2) (smallMassVolterraRegion ui F C K b0) := by
  have hClosed := (smallMassVolterraRegion_isCompact hSource hC hK (b0 := b0)).isClosed
  have hKernel := (source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 0).2.2.2.2.1
  apply sidewaysVolterraOperator_continuousOn_closed_region hClosed hKernel hf
  · intro p hp
    exact ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC p.1 p.2).mp hp.1).2.2
  · intro p hp σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1

end ExtensionPrinciple.Proofs
