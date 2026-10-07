import ExtensionPrinciple.Proofs.ClosedRegionVolterraAbsoluteBound
import ExtensionPrinciple.Proofs.SmallObservationChargeIncrement
import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallMassVolterraUnitResolvent
import ExtensionPrinciple.Proofs.SmallMassVolterraAgeMoment
import ExtensionPrinciple.Proofs.SmallMassWeakPotential

/-! The charge contribution to remainder forcing, latest TeX1335–1340.
The comparison is restricted to S intersected with σ≤s; all charge, W,
kernel and age estimates are internally produced there. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_charge_forcing_bound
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
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let We := closedRegionContinuousExtension
      (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
    |sidewaysVolterraOperator
      (fun p : Point => radiusCylinderChartWavePotential F C p.1 p.2)
      (fun p : Point => (radiusCylinderBoundaryCoefficient F C c p.1-
        radiusCylinderBoundaryCoefficient F C c s)*We p) s t| ≤
      16*Real.sqrt 2*Real.sqrt (3*(1+K)*Internal.boundaryObservation F C c C.a0 C.a1)*
        ((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/
        Real.sqrt (radiusCylinderChartRadius F C s t) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let S' := S ∩ {q : Point | q.1 ≤ s}
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let A := 3*(1+K)
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let We := closedRegionContinuousExtension hClosed W
  let V : Point → ℝ := fun q => radiusCylinderChartWavePotential F C q.1 q.2
  let a : ℝ → ℝ := radiusCylinderBoundaryCoefficient F C c
  let f : Point → ℝ := fun q => (a q.1-a s)*We q
  let g : Point → ℝ := fun q => Real.sqrt (s-q.1)
  let N := 2*Real.sqrt (A*E)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hA : 0 ≤ A := by dsimp [A]; have := zero_le_one.trans hK; positivity
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1
  have hs : s ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1) :=
    ⟨hp.2.1.trans hChart.2.2,hChart.1.2⟩
  have hT := (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hE : 0 ≤ E := (intervalIntegral.integral_nonneg hT
    (fun σ _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c σ))).trans
    (radiusCylinder_chartObservation_partial_radial_budget hSource hC c ⟨hT,le_rfl⟩)
  have hFields := source_smallMassVolterraRegion_fields_continuousOn (K := K) hSource hC hb0 c
  have hBoundary := source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
    hSource hC hGeometry hK hb0 c
  have hV : ContinuousOn V S' := hFields.2.2.2.2.1.mono (fun q hq => hq.1)
  have hf : ContinuousOn f S' :=
    ((hBoundary.1.sub continuousOn_const).mul We.continuous.continuousOn).mono (fun q hq => hq.1)
  have hg : ContinuousOn g S' := (continuousOn_const.sub continuousOn_fst).sqrt
  have hClosed' : IsClosed S' := hClosed.inter (isClosed_le continuous_fst continuous_const)
  have hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S' := by
    intro σ hσ z hz
    exact ⟨(smallMassVolterraRegion_integration_points hSource hC hK hp hσ hz).1,hσ.2⟩
  have hKernel : ∀ q ∈ S', 0 ≤ V q := by
    intro q hq
    exact (source_radiusCylinder_small_observation_weak_potential_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hq.1).1
  have hBound : ∀ q ∈ S', |f q| ≤ N*g q := by
    intro q hq
    have hChartq := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC q.1 q.2).mp hq.1.1
    have hσ : q.1 ∈ Set.Icc (K*C.radius) (radiusCylinderBoundaryTime F C C.a1) :=
      ⟨hq.1.2.1.trans hChartq.2.2,hChartq.1.2⟩
    have hCharge := source_radiusCylinder_boundaryCoefficient_increment
      hSource hC hGeometry hK c hBudget hσ hs hq.2
    change |a q.1-a s| ≤ Real.sqrt (A*(s-q.1)*E) at hCharge
    have hFactor : A*(s-q.1)*E = (A*E)*(s-q.1) := by ring
    rw [hFactor,Real.sqrt_mul (mul_nonneg hA hE)] at hCharge
    have hWspec := smallMassVolterraUnitResolvent_spec
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
    have hWeValue : We q = W ⟨q,hq.1⟩ :=
      closedRegionContinuousExtension_apply_eq hClosed W q hq.1
    have hWBounds : 1 ≤ We q ∧ We q ≤ 2 := by
      rw [hWeValue]
      exact hWspec.2.1 ⟨q,hq.1⟩
    have hWeAbs : |We q| ≤ 2 := by
      rw [abs_of_nonneg (zero_le_one.trans hWBounds.1)]
      exact hWBounds.2
    calc
      |f q| = |a q.1-a s| * |We q| := abs_mul _ _
      _ ≤ (Real.sqrt (A*E)*g q)*2 :=
        mul_le_mul hCharge hWeAbs (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = N*g q := by dsimp [N]; ring
  have hDom := closedRegion_sidewaysVolterraOperator_abs_bound hClosed' hV hf hg
    hChart.2.2 hPoints hKernel hBound
  have hAge := source_radiusCylinder_small_observation_age_moment_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change sidewaysVolterraOperator V g s t ≤
    8*Real.sqrt 2*M/Real.sqrt (radiusCylinderChartRadius F C s t) at hAge
  have hN : 0 ≤ N := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hResult := hDom.trans (mul_le_mul_of_nonneg_left hAge hN)
  change |sidewaysVolterraOperator V f s t| ≤
    16*Real.sqrt 2*Real.sqrt (A*E)*M/Real.sqrt (radiusCylinderChartRadius F C s t)
  convert hResult using 1 <;> dsimp [N] <;> ring

end ExtensionPrinciple.Proofs
