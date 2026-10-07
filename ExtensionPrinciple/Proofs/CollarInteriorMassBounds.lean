import ExtensionPrinciple.Proofs.CollarMassBounds
import ExtensionPrinciple.Proofs.CylinderChartContainment
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! Interior mass bounds on an actual radius cylinder, latest TeX 979.
The radius boundary and cumulative incoming flux are derived from the source
and accepted boundary balance; neither is an additional estimate premise. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On the full actual cylinder, mass lies between zero and the initial
boundary mass plus the total incoming boundary flux. -/
theorem source_radiusCylinder_interiorMass_collar_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C) :
    0 ≤ F.m p.1 p.2 ∧
      F.m p.1 p.2 ≤
        Internal.boundaryTrace C F.m C.a0 + radiusCylinderIncomingFluxTotal F C := by
  have hpQ := hp.1
  have hui : ui ≤ p.1 := (originalTriangle_mem_iff ui p).mp hpQ |>.1
  have huv : p.1 ≤ p.2 := (originalTriangle_mem_iff ui p).mp hpQ |>.2.1
  have hu0 : p.1 < 0 := (originalTriangle_mem_iff ui p).mp hpQ |>.2.2.1
  have hv0 : p.2 ≤ 0 := (originalTriangle_mem_iff ui p).mp hpQ |>.2.2.2
  have hAxisPoint : (p.1, p.1) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (p.1, p.1)).mpr
      ⟨hui, le_rfl, hu0, le_of_lt hu0⟩
  have hCentre := hSource.2.1
  have hAxisMass := (hCentre.2.2.2.1 p.1 hAxisPoint).2.1
  have hMassMono := mass_outgoing_monotoneOn
    hSource hui hu0
  have hpIcc : p.2 ∈ Set.Icc p.1 0 := ⟨huv, hv0⟩
  have hMassNonneg : 0 ≤ F.m p.1 p.2 := by
    calc
      0 = F.m p.1 p.1 := hAxisMass.symm
      _ ≤ F.m p.1 p.2 := hMassMono ⟨le_rfl, le_of_lt hu0⟩ hpIcc huv

  have huC : p.1 ∈ Set.Icc C.a0 C.a1 := hp.2.1
  have hBoundary := hC.2.2 p.1 huC
  have hBoundaryCoordinates :=
    (originalTriangle_offAxis_mem_iff ui (p.1, C.boundary p.1)).mp hBoundary.1
  have hBoundaryIcc : C.boundary p.1 ∈ Set.Icc p.1 0 :=
    ⟨le_of_lt hBoundaryCoordinates.2.1, hBoundaryCoordinates.2.2⟩
  have hvBoundary := (radiusCylinder_point_label_bounds hSource hC hp).2.1
  have hMassToBoundary := hMassMono hpIcc hBoundaryIcc hvBoundary
  have hCumulative := radiusCylinder_boundaryMass_cumulative_bounds hSource hC
  have hBoundaryMassBound := (hCumulative.2.2 p.1 huC).2
  have hMassUpper : F.m p.1 p.2 ≤
      Internal.boundaryTrace C F.m C.a0 + radiusCylinderIncomingFluxTotal F C := by
    calc
      F.m p.1 p.2 ≤ F.m p.1 (C.boundary p.1) := hMassToBoundary
      _ = Internal.boundaryTrace C F.m p.1 := rfl
      _ ≤ Internal.boundaryTrace C F.m C.a0 +
          radiusCylinderIncomingFluxTotal F C := hBoundaryMassBound
  exact ⟨hMassNonneg, hMassUpper⟩

end ExtensionPrinciple.Proofs
