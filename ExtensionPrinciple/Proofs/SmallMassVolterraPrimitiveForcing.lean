import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraDomination
import ExtensionPrinciple.Proofs.SmallMassVolterraBoundaryContinuity
import ExtensionPrinciple.Proofs.SmallObservationPrimitiveBound

/-! The primitive contribution to the exact remainder forcing,
latest TeX1333–1335. Source primitive estimates and the proved q=1/2
weighted kernel estimate are consumed internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_primitive_forcing_bound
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
    |sidewaysVolterraOperator
      (fun p : Point => radiusCylinderChartWavePotential F C p.1 p.2)
      (fun p : Point => ∫ σ in radiusCylinderChartAxisTime F C p.1..p.2,
        radiusCylinderChartRadialBoundary F C c σ) s t| ≤
      (32/3:ℝ)*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)*
        Real.sqrt (K*Internal.boundaryObservation F C c C.a0 C.a1)*
        (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let D : Point → ℝ := fun p => ∫ σ in radiusCylinderChartAxisTime F C p.1..p.2,
    radiusCylinderChartRadialBoundary F C c σ
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hT : 0 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hBudgetE := radiusCylinder_chartObservation_partial_radial_budget hSource hC c
    ⟨hT,le_rfl⟩
  have hE : 0 ≤ E := (intervalIntegral.integral_nonneg hT
    (fun σ _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c σ))).trans hBudgetE
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hD : ContinuousOn D S :=
    (source_smallMassVolterraRegion_charge_and_radialPrimitive_continuousOn
      hSource hC hGeometry hK hb0 c).2
  have hBound : ∀ p ∈ S,
      |D p| ≤ Real.sqrt (K*E)*(radiusCylinderChartRadius F C p.1 p.2)^((1:ℝ)/2) := by
    intro p hps
    have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC p.1 p.2).mp hps.1
    have hPrimitive := source_radiusCylinder_late_boundary_primitive_bound
      hSource hC hGeometry hK c hps.1 (hps.2.1.trans hChart.2.2)
    change |D p| ≤ Real.sqrt (K*radiusCylinderChartRadius F C p.1 p.2*E) at hPrimitive
    have hFactor : K*radiusCylinderChartRadius F C p.1 p.2*E =
        (K*E)*radiusCylinderChartRadius F C p.1 p.2 := by ring
    rw [hFactor,Real.sqrt_mul (mul_nonneg hK0 hE),
      Real.sqrt_eq_rpow (radiusCylinderChartRadius F C p.1 p.2)] at hPrimitive
    exact hPrimitive
  have hDom := source_radiusCylinder_small_observation_weighted_volterra_domination
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
    (q := (1:ℝ)/2) (by norm_num) (Real.sqrt_nonneg (K*E)) hD hBound
  have hExp : (1:ℝ)/2-1 = -(1:ℝ)/2 := by norm_num
  rw [hExp] at hDom
  change |sidewaysVolterraOperator
      (fun p : Point => radiusCylinderChartWavePotential F C p.1 p.2) D s t| ≤
    (32/3:ℝ)*M*Real.sqrt (K*E)*
      (radiusCylinderChartRadius F C s t)^(-(1:ℝ)/2)
  convert hDom using 1 <;> ring

end ExtensionPrinciple.Proofs
