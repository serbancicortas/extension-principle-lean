import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingRadialDecomposition
import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingDecomposition
import ExtensionPrinciple.Proofs.SmallMassVolterraRadialEstimate
import ExtensionPrinciple.Proofs.SmallMassVolterraRemainderScale
import ExtensionPrinciple.Proofs.SmallMassVolterraRemainder
import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraResolvent
import ExtensionPrinciple.Proofs.SmallMassWeakPotential
import ExtensionPrinciple.Proofs.SmallMassVolterraAgeMoment
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraLinearOperator

/-! The joint actual-point source package for the small-mass Volterra
construction, latest TeX 1320–1374. The weighted operator, unique unit
resolvent, double-age, weak-collar, and actual derivative exports are imported
from their source-facing modules. This theorem joins the actual
resolvent point bounds to the literal remainder decomposition, its source
scale, and the radial derivative sign. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Joint actual-source data for the constructed Volterra resolvent at one
certified point: its pointwise bounds, exact scalar/remainder decomposition,
source-scale remainder estimate, and radial sign. The incoming and outgoing
derivative packages remain direct imports as separate actual-source exports. -/
theorem source_smallMassVolterra_actual_data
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
    let a := radiusCylinderBoundaryCoefficient F C c
    let D : Point → ℝ := fun q =>
      ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
        radiusCylinderChartRadialBoundary F C c σ
    let ψ := radiusCylinderChartShiftedScalar F C c
    let r := radiusCylinderChartRadius F C s t
    let d := radiusCylinderIncomingRate F C
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)
    let Wr := -(∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t*We (σ,t))/d
    (1 ≤ We (s,t) ∧ We (s,t) ≤ 2) ∧
    ψ s t = a s*We (s,t)+D (s,t)+Rem ⟨(s,t),hp⟩ ∧
    |Rem ⟨(s,t),hp⟩| ≤ smallMassVolterraRemainderConstant K *
      M/Real.sqrt r*Real.sqrt E ∧
    0 ≤ -Wr ∧ -Wr ≤ 16*M/r^2 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let S := smallMassVolterraRegion ui F C K (32*M)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let a := radiusCylinderBoundaryCoefficient F C c
  let D : Point → ℝ := fun q =>
    ∫ σ in radiusCylinderChartAxisTime F C q.1..q.2,
      radiusCylinderChartRadialBoundary F C c σ
  let ψ := radiusCylinderChartShiftedScalar F C c
  let r := radiusCylinderChartRadius F C s t
  let d := radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)
  let J := ∫ σ in t..s,
    radiusCylinderChartWavePotential F C σ t*We (σ,t)
  let Wr := -J/d
  change (1 ≤ We (s,t) ∧ We (s,t) ≤ 2) ∧
    ψ s t = a s*We (s,t)+D (s,t)+Rem ⟨(s,t),hp⟩ ∧
    |Rem ⟨(s,t),hp⟩| ≤ smallMassVolterraRemainderConstant K *
      M/Real.sqrt r*Real.sqrt E ∧
    0 ≤ -Wr ∧ -Wr ≤ 16*M/r^2

  have hSpec := smallMassVolterraUnitResolvent_spec
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  have hPointBounds : 1 ≤ We (s,t) ∧ We (s,t) ≤ 2 := by
    have hWeValue := closedRegionContinuousExtension_apply_eq hClosed W (s,t) hp
    rw [hWeValue]
    exact hSpec.2.1 ⟨(s,t),hp⟩
  have hLiteral : ψ s t = a s*We (s,t)+D (s,t)+Rem ⟨(s,t),hp⟩ := by
    have hRemValue := smallMassVolterraRemainder_apply
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation ⟨(s,t),hp⟩
    have hRemFormula : Rem ⟨(s,t),hp⟩ =
        ψ s t-a s*We (s,t)-D (s,t) := by
      simpa only [Rem,ψ,a,D,We] using hRemValue
    calc
      ψ s t = a s*We (s,t)+D (s,t)+(ψ s t-a s*We (s,t)-D (s,t)) := by ring
      _ = a s*We (s,t)+D (s,t)+Rem ⟨(s,t),hp⟩ := by rw [← hRemFormula]
  have hRscale := source_smallMassVolterraRegion_remainder_source_scale
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hRscale' : |Rem ⟨(s,t),hp⟩| ≤
      smallMassVolterraRemainderConstant K*M/Real.sqrt r*Real.sqrt E := by
    simpa only [Rem,M,E,r] using hRscale
  have hRadial := source_radiusCylinder_small_observation_radial_resolvent_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change 0 ≤ (∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t*We (σ,t))/d ∧
    (∫ σ in t..s,
      radiusCylinderChartWavePotential F C σ t*We (σ,t))/d ≤ 16*M/r^2 at hRadial
  have hWr : 0 ≤ -Wr ∧ -Wr ≤ 16*M/r^2 := by
    simpa only [Wr,J,neg_div,neg_neg] using hRadial
  exact ⟨hPointBounds,hLiteral,hRscale',hWr⟩

end ExtensionPrinciple.Proofs
