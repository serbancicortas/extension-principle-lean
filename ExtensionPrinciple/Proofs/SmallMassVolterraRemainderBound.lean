import ExtensionPrinciple.Proofs.SmallMassVolterraRemainderResidualNorm
import ExtensionPrinciple.Proofs.SmallNormResidualBound

/-! Actual remainder estimate in latest TeX1337–1340. The weighted residual
budget and operator norm are proved source outputs; neither is a premise. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassVolterraRegion_remainder_bound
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
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let S := smallMassVolterraRegion ui F C K (32*M)
    let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    ∀ p : S, |Rem p| ≤
      2*M*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*
        (radiusCylinderChartRadius F C p.1.1 p.1.2)^(-(1:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  let q := -(1:ℝ)/2
  let hq : q = 0 ∨ q = (1:ℝ)/2 ∨ q = -(1:ℝ)/2 := Or.inr (Or.inr rfl)
  let f := smallMassVolterraWeight hSource hC hb0 q Rem
  let A := smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation hq
  let B := (32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)
  have hResidual := source_smallMassVolterraRegion_remainder_residual_norm_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
  change ‖f-A f‖ ≤ M*B at hResidual
  have hOperator : ‖A‖ ≤ (1:ℝ)/3 :=
    smallMassWeightedVolterraLinearOperator_norm_le
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hq
  have hNorm : ‖f‖ ≤ 2*(M*B) :=
    (smallNorm_residual_bound A hOperator f).trans
      (mul_le_mul_of_nonneg_left hResidual (by norm_num))
  change ∀ p : S, |Rem p| ≤
    2*M*B*(radiusCylinderChartRadius F C p.1.1 p.1.2)^(-(1:ℝ)/2)
  intro p
  let r := radiusCylinderChartRadius F C p.1.1 p.1.2
  have hr : 0 < r := lt_of_lt_of_le hb0 p.2.2.2
  have hEval : |f p| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm p
  have hPoint : |f p| ≤ 2*(M*B) := hEval.trans hNorm
  have hWeightValue : f p = r^(-q)*Rem p :=
    smallMassVolterraWeight_apply hSource hC hb0 q Rem p
  have hAbs : |f p| = r^(-q)*|Rem p| := by
    rw [hWeightValue,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.le (-q))]
  have hCancel : r^q*r^(-q) = 1 := by
    rw [← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero]
  have hScaled := mul_le_mul_of_nonneg_left hPoint (Real.rpow_nonneg hr.le q)
  rw [hAbs] at hScaled
  have hLeft : r^q*(r^(-q)*|Rem p|) = |Rem p| := by
    rw [← mul_assoc,hCancel,one_mul]
  rw [hLeft] at hScaled
  calc
    |Rem p| ≤ r^q*(2*(M*B)) := hScaled
    _ = 2*M*B*r^(-(1:ℝ)/2) := by dsimp [q]; ring

end ExtensionPrinciple.Proofs
