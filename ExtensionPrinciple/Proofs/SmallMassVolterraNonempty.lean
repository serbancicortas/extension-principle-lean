import ExtensionPrinciple.Proofs.SmallMassVolterraRegion
import ExtensionPrinciple.Proofs.CylinderChartOuterBoundary
import ExtensionPrinciple.Proofs.BoundaryTimeDuration

/-! Nonemptiness of the source weighted region, latest TeX1241–1263.
The actual diagonal boundary point at K L is a witness; no independent
nonemptiness assumption is introduced. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem smallMassVolterraRegion_nonempty
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hRadius : b0 ≤ C.radius)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1) :
    (smallMassVolterraRegion ui F C K b0).Nonempty := by
  have hTime := radiusCylinder_boundaryDuration_eq_time_difference hSource hC
    (a := C.a0) (b := C.a1) ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1.le
  rw [(radiusCylinder_chart_boundary_normalization hSource hC).1,sub_zero] at hTime
  have hCoordinate : K*C.radius ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨mul_nonneg (zero_le_one.trans hK) hC.2.1.le,hBudget.trans_eq hTime⟩
  have hBoundary := radiusCylinder_chart_outer_boundary hSource hC (K*C.radius) hCoordinate
  exact ⟨(K*C.radius,K*C.radius),hBoundary.1,le_rfl,hRadius.trans_eq hBoundary.2.1.symm⟩

end ExtensionPrinciple.Proofs
