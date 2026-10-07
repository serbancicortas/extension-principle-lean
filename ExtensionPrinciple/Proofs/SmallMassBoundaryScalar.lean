import ExtensionPrinciple.Proofs.SmallMassChargeBound
import ExtensionPrinciple.Proofs.SmallObservationPrimitiveBound
import ExtensionPrinciple.Proofs.SmallObservationBoundaryCoefficient

/-! The late boundary scalar estimate, latest TeX 1431–1436. The charge
and primitive bounds are produced from the source hypotheses; no estimate is
added to the theorem's assumptions. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_radiusCylinder_small_observation_boundary_scalar_bound
    {ui κ K δ s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : (K+2)*C.radius ≤ s)
    (hSize : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    (radiusCylinderChartShiftedBoundary F C c s)^2/(2*C.radius) ≤
      (smallMassAnnulusChargeConstant κ K)^2*M^2/C.radius +
        K*Internal.boundaryObservation F C c C.a0 C.a1 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let γ := radiusCylinderChartAxisTime F C s
  let P : ℝ := ∫ σ in γ..s, radiusCylinderChartRadialBoundary F C c σ
  let a := radiusCylinderBoundaryCoefficient F C c
  let Q := smallMassAnnulusChargeConstant κ K
  change (radiusCylinderChartShiftedBoundary F C c s)^2/(2*C.radius) ≤
    Q^2*M^2/C.radius + K*E

  have hRadius : 0 < C.radius := hC.2.1
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hQ : 0 < Q := smallMassAnnulusChargeConstant_pos hκ hK
  have hLateK : K*C.radius ≤ s := by
    have hStep : K*C.radius ≤ (K+2)*C.radius := by
      nlinarith [hC.2.1]
    exact hStep.trans hLate
  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hs
  have hRadiusTop : radiusCylinderChartRadius F C s s = C.radius := by
    simpa only using hRadial.2.2.1
  have hCharge := source_radiusCylinder_small_observation_annulus_charge_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hs hLate hSize
  have hChargeBound : |a s| ≤ Q*M := by
    simpa only [a,Q,M,smallMassAnnulusChargeConstant] using hCharge.2
  have hChargeSquare : (a s)^2 ≤ (Q*M)^2 := by
    have hBoundNonneg : 0 ≤ Q*M := mul_nonneg hQ.le hM.le
    have h := (sq_le_sq₀ (abs_nonneg (a s)) hBoundNonneg).2 hChargeBound
    simpa only [sq_abs] using h

  have hChartPoint : (s,s) ∈ radiusCylinderChartPoints
      (originalTriangle ui) F C := by
    apply (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC s s).mpr
    exact ⟨hs,hRadial.1.le,le_rfl⟩
  have hPrimitiveBound := source_radiusCylinder_late_boundary_primitive_bound
    hSource hC hGeometry hK c hChartPoint hLateK
  have hTimeNonneg : 0 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    hs.1.trans hs.2
  have hObservationBudget := radiusCylinder_chartObservation_partial_radial_budget
    hSource hC c ⟨hTimeNonneg,le_rfl⟩
  have hObservationNonneg : 0 ≤ E := by
    dsimp [E]
    exact (intervalIntegral.integral_nonneg hTimeNonneg
      (fun t _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c t))).trans
      hObservationBudget
  have hPrimitiveRadicand : 0 ≤ K*C.radius*E := by positivity
  have hPrimitiveSquare : P^2 ≤ K*C.radius*E := by
    have h := (sq_le_sq₀ (abs_nonneg P)
      (Real.sqrt_nonneg (K*C.radius*E))).2
        (by simpa only [P,γ,hRadiusTop] using hPrimitiveBound)
    simpa only [sq_abs, Real.sq_sqrt hPrimitiveRadicand] using h

  have hBoundaryIdentity :
      radiusCylinderChartShiftedBoundary F C c s = a s + P := by
    dsimp [a,radiusCylinderBoundaryCoefficient,P,γ]
    ring
  have hBoundarySquare :
      (radiusCylinderChartShiftedBoundary F C c s)^2 ≤
        2*(a s)^2+2*P^2 := by
    rw [hBoundaryIdentity]
    nlinarith only [sq_nonneg (a s-P)]
  have hChargeScaled : (a s)^2/C.radius ≤ (Q*M)^2/C.radius :=
    div_le_div_of_nonneg_right hChargeSquare hRadius.le
  have hPrimitiveScaled : P^2/C.radius ≤ K*E := by
    calc
      P^2/C.radius ≤ (K*C.radius*E)/C.radius :=
        div_le_div_of_nonneg_right hPrimitiveSquare hRadius.le
      _ = K*E := by
        field_simp [ne_of_gt hRadius]
        <;> ring
  calc
    (radiusCylinderChartShiftedBoundary F C c s)^2/(2*C.radius) ≤
        (2*(a s)^2+2*P^2)/(2*C.radius) :=
      div_le_div_of_nonneg_right hBoundarySquare
        (mul_pos (by norm_num : (0:ℝ)<2) hRadius).le
    _ = (a s)^2/C.radius + P^2/C.radius := by
      field_simp [ne_of_gt hRadius]
      <;> ring
    _ ≤ (Q*M)^2/C.radius + K*E := add_le_add hChargeScaled hPrimitiveScaled
    _ = Q^2*M^2/C.radius + K*E := by
      rw [mul_pow]

end ExtensionPrinciple.Proofs
