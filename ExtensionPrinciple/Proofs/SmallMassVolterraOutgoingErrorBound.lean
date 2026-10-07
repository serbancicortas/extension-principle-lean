import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingErrorIdentity
import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingEstimate
import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingPrimitiveBound
import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingRemainderAbsorption

/-! The outgoing scalar error estimate from the exact source integral identity,
latest TeX1367–1373. The resolvent, radial primitive, and remainder estimates
are all consumed from their proved source-facing providers. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_outgoing_error_bound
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
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let S := smallMassVolterraRegion ui F C K (32*M)
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
    let We := closedRegionContinuousExtension hClosed W
    let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let Re := closedRegionContinuousExtension hClosed Rem
    let B := (32/3:ℝ)*Real.sqrt (K*E)+
      16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)
    |radiusCylinderChartShiftedScalarS F C c s t -
        radiusCylinderChartShiftedScalarS F C c s s| ≤
      4*M*|radiusCylinderBoundaryCoefficient F C c s|/
        (radiusCylinderChartRadius F C s t)^2 +
      M*((8/3:ℝ)*Real.sqrt (K*E)+(1/10:ℝ)*B)*
        (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let Re := closedRegionContinuousExtension hClosed Rem
  let B := (32/3:ℝ)*Real.sqrt (K*E)+
    16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)
  let r := radiusCylinderChartRadius F C s t
  let a := radiusCylinderBoundaryCoefficient F C c
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  change |radiusCylinderChartShiftedScalarS F C c s t -
      radiusCylinderChartShiftedScalarS F C c s s| ≤
    4*M*|a s|/r^2 + M*((8/3:ℝ)*Real.sqrt (K*E)+(1/10:ℝ)*B)*r^(-(3:ℝ)/2)
  have hIdentity := source_smallMassVolterraRegion_outgoing_error_identity
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change radiusCylinderChartShiftedScalarS F C c s t -
      radiusCylinderChartShiftedScalarS F C c s s =
    a s*(∫ z in t..s, radiusCylinderChartWavePotential F C s z*We (s,z)) +
      (∫ z in t..s, radiusCylinderChartWavePotential F C s z*D (s,z)) +
      (∫ z in t..s, radiusCylinderChartWavePotential F C s z*Re (s,z)) at hIdentity
  have hResolvent := source_radiusCylinder_small_observation_outgoing_resolvent_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hPrimitive := source_smallMassVolterraRegion_outgoing_primitive_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hRemainder := source_smallMassVolterraRegion_outgoing_remainder_absorbed
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hUnitNonneg : 0 ≤ ∫ z in t..s,
      radiusCylinderChartWavePotential F C s z*We (s,z) := hResolvent.1
  have hUnitBound : |a s*(∫ z in t..s,
      radiusCylinderChartWavePotential F C s z*We (s,z))| ≤
      4*M*|a s|/r^2 := by
    rw [abs_mul, abs_of_nonneg hUnitNonneg]
    have hScaled := mul_le_mul_of_nonneg_left hResolvent.2 (abs_nonneg (a s))
    change abs (a s)*(∫ z in t..s,
      radiusCylinderChartWavePotential F C s z*We (s,z)) ≤
      abs (a s)*(4*M/r^2) at hScaled
    calc
      abs (a s)*(∫ z in t..s,
        radiusCylinderChartWavePotential F C s z*We (s,z)) ≤ abs (a s)*(4*M/r^2) := hScaled
      _ = 4*M*abs (a s)/r^2 := by ring
  have hPrimitiveBound : |∫ σ in t..s,
      radiusCylinderChartWavePotential F C s σ*D (s,σ)| ≤
      (8/3:ℝ)*M*Real.sqrt (K*E)*r^(-(3:ℝ)/2) := by
    change |∫ σ in t..s, radiusCylinderChartWavePotential F C s σ *
        (∫ z in radiusCylinderChartAxisTime F C s..σ,
          radiusCylinderChartRadialBoundary F C c z)| ≤ _
    exact hPrimitive
  have hRemainderBound : |∫ σ in t..s,
      radiusCylinderChartWavePotential F C s σ*Re (s,σ)| ≤
      (1/10:ℝ)*M*B*r^(-(3:ℝ)/2) := by
    change |∫ σ in t..s, radiusCylinderChartWavePotential F C s σ*Re (s,σ)| ≤ _
    exact hRemainder
  rw [hIdentity]
  calc
    |a s*(∫ z in t..s, radiusCylinderChartWavePotential F C s z*We (s,z)) +
        (∫ z in t..s, radiusCylinderChartWavePotential F C s z*D (s,z)) +
        (∫ z in t..s, radiusCylinderChartWavePotential F C s z*Re (s,z))| ≤
      (|a s*(∫ z in t..s, radiusCylinderChartWavePotential F C s z*We (s,z))|+
        |∫ z in t..s, radiusCylinderChartWavePotential F C s z*D (s,z)|)+
        |∫ z in t..s, radiusCylinderChartWavePotential F C s z*Re (s,z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (4*M*|a s|/r^2 +
        (8/3:ℝ)*M*Real.sqrt (K*E)*r^(-(3:ℝ)/2)) +
        (1/10:ℝ)*M*B*r^(-(3:ℝ)/2) :=
      add_le_add (add_le_add hUnitBound hPrimitiveBound) hRemainderBound
    _ = 4*M*|a s|/r^2 +
        M*((8/3:ℝ)*Real.sqrt (K*E)+(1/10:ℝ)*B)*r^(-(3:ℝ)/2) := by ring

end ExtensionPrinciple.Proofs
