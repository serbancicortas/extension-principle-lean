import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingErrorBound
import ExtensionPrinciple.Proofs.SidewaysChartBoundary
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! The outgoing coefficient and its actual boundary derivative estimate,
latest TeX1367–1373. The derivative is the source sideways-boundary law;
the estimate combines only the proved outgoing source error bound with the
observation's positivity consequences. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The fixed K-dependent coefficient in the outgoing derivative estimate. -/
def smallMassVolterraOutgoingErrorConstant (K : ℝ) : ℝ :=
  4+(8/3:ℝ)*Real.sqrt K+(1/10:ℝ)*
    ((32/3:ℝ)*Real.sqrt K+16*Real.sqrt 2*Real.sqrt (3*(1+K)))

theorem smallMassVolterraOutgoingErrorConstant_pos {K : ℝ} (hK : 1 ≤ K) :
    0 < smallMassVolterraOutgoingErrorConstant K := by
  unfold smallMassVolterraOutgoingErrorConstant
  positivity

private theorem outgoing_error_coefficient_absorption
    {K E M r a : ℝ} (hK : 1 ≤ K) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hr : 0 < r) :
    4*M*|a|/r^2+
      M*((8/3:ℝ)*Real.sqrt (K*E)+(1/10:ℝ)*
        ((32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)))*
        r^(-(3:ℝ)/2) ≤
      smallMassVolterraOutgoingErrorConstant K *
        (M*|a|/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hCoef0 : 0 ≤ 3*(1+K) := by positivity
  let X := M*|a|/r^2
  let Y := M*Real.sqrt E*r^(-(3:ℝ)/2)
  let S := (8/3:ℝ)*Real.sqrt K+(1/10:ℝ)*
    ((32/3:ℝ)*Real.sqrt K+16*Real.sqrt 2*Real.sqrt (3*(1+K)))
  have hRaw :
      4*M*|a|/r^2+
        M*((8/3:ℝ)*Real.sqrt (K*E)+(1/10:ℝ)*
          ((32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)))*
          r^(-(3:ℝ)/2) = 4*X+S*Y := by
    simp only [Real.sqrt_mul hK0,Real.sqrt_mul hCoef0]
    dsimp [X,Y,S]
    ring
  have hX : 0 ≤ X := by
    dsimp [X]
    positivity
  have hY : 0 ≤ Y := by
    dsimp [Y]
    positivity
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  calc
    4*M*|a|/r^2+
        M*((8/3:ℝ)*Real.sqrt (K*E)+(1/10:ℝ)*
          ((32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)))*
          r^(-(3:ℝ)/2) = 4*X+S*Y := hRaw
    _ ≤ 4*(X+Y)+S*(X+Y) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hX) hS
    _ = smallMassVolterraOutgoingErrorConstant K *
        (M*|a|/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2)) := by
      dsimp [smallMassVolterraOutgoingErrorConstant,X,Y,S]
      ring

/-- The source sideways-boundary derivative and outgoing scalar error bound
hold jointly at every certified point of the actual entered region. -/
theorem source_smallMassVolterraRegion_outgoing_derivative_error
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
    HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c)
      (radiusCylinderChartShiftedScalarS F C c s s+
        radiusCylinderChartRadialBoundary F C c s)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let β := radiusCylinderChartShiftedScalarS F C c s s+
      radiusCylinderChartRadialBoundary F C c s
    |radiusCylinderChartShiftedScalarS F C c s t-β+
        radiusCylinderChartRadialBoundary F C c s| ≤
      smallMassVolterraOutgoingErrorConstant K *
        (M*|radiusCylinderBoundaryCoefficient F C c s|/
          (radiusCylinderChartRadius F C s t)^2+
          M*Real.sqrt E*(radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2)) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let r := radiusCylinderChartRadius F C s t
  let a := radiusCylinderBoundaryCoefficient F C c
  let β := radiusCylinderChartShiftedScalarS F C c s s+
    radiusCylinderChartRadialBoundary F C c s
  change HasDerivWithinAt (radiusCylinderChartShiftedBoundary F C c) β
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
    |radiusCylinderChartShiftedScalarS F C c s t-β+
        radiusCylinderChartRadialBoundary F C c s| ≤
      smallMassVolterraOutgoingErrorConstant K *
        (M*|a s|/r^2+M*Real.sqrt E*r^(-(3:ℝ)/2))
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hBoundary := (radiusCylinder_chart_sideways_boundary
    hSource hC c hChart.1).2.2
  have hRaw := source_smallMassVolterraRegion_outgoing_error_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  have hM : 0 < M := by dsimp [M]; positivity
  have hT : 0 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hObservationBudget := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c ⟨hT,le_rfl⟩
  have hE : 0 ≤ E := by
    dsimp [E]
    exact (intervalIntegral.integral_nonneg hT
      (fun σ _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c σ))).trans
      hObservationBudget
  have hCoeff := outgoing_error_coefficient_absorption
    (K := K) (E := E) (M := M) (r := r) (a := a s) hK hE hM.le
    (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<32) hM) hp.2.2)
  have hExpression :
      radiusCylinderChartShiftedScalarS F C c s t-β+
        radiusCylinderChartRadialBoundary F C c s =
      radiusCylinderChartShiftedScalarS F C c s t-
        radiusCylinderChartShiftedScalarS F C c s s := by
    dsimp [β]
    ring
  refine ⟨hBoundary, ?_⟩
  have hRaw' :
      |radiusCylinderChartShiftedScalarS F C c s t-
          radiusCylinderChartShiftedScalarS F C c s s| ≤
        4*M*|a s|/r^2+
          M*((8/3:ℝ)*Real.sqrt (K*E)+(1/10:ℝ)*
            ((32/3:ℝ)*Real.sqrt (K*E)+
              16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)))*r^(-(3:ℝ)/2) := by
    change |radiusCylinderChartShiftedScalarS F C c s t-
        radiusCylinderChartShiftedScalarS F C c s s| ≤ _ at hRaw
    exact hRaw
  rw [hExpression]
  exact hRaw'.trans hCoeff

end ExtensionPrinciple.Proofs
