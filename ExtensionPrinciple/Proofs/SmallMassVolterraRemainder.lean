import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent

/-! Literal source remainder in latest TeX1320–1326. Its carrier is exactly
the certified entered region. W is the already proved unique unit resolvent;
source regularity supplies continuity of every term in the literal formula. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

def smallMassVolterraRemainder
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0) :
    C(smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)),ℝ) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let We := closedRegionContinuousExtension
    (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 c
  have hBoundary := source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
    hSource hC hGeometry hK hb0 c
  have hOutput := (hFields.2.2.2.1.sub
    (hBoundary.1.mul We.continuous.continuousOn)).sub hBoundary.2
  exact ⟨fun p => radiusCylinderChartShiftedScalar F C c p.1.1 p.1.2 -
    radiusCylinderBoundaryCoefficient F C c p.1.1*We p.1 -
      (∫ σ in radiusCylinderChartAxisTime F C p.1.1..p.1.2,
        radiusCylinderChartRadialBoundary F C c σ),
    continuousOn_iff_continuous_restrict.mp hOutput⟩

/-- The remainder is precisely the source's exact decomposition, on its
certified carrier; the extension is evaluated only at a point of that carrier. -/
theorem smallMassVolterraRemainder_apply
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (p : smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))) :
    smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation p =
    radiusCylinderChartShiftedScalar F C c p.1.1 p.1.2 -
      radiusCylinderBoundaryCoefficient F C c p.1.1 *
        closedRegionContinuousExtension
          (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
          (smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
            hMass hBudget hδ hObservation) p.1 -
      (∫ σ in radiusCylinderChartAxisTime F C p.1.1..p.1.2,
        radiusCylinderChartRadialBoundary F C c σ) := by
  rfl

end ExtensionPrinciple.Proofs
