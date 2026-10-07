import ExtensionPrinciple.Proofs.SmallMassVolterraIncomingErrorBound
import ExtensionPrinciple.Proofs.SmallMassWeakChartRates

/-! The normalized incoming radial error from the original scalar identity,
latest TeX1352–1366. The literal constant depends only on K. The source
weak-rate bound supplies every division premise; ψT/B and −∫VW/B are the
radial coefficients characterized by the proved scalar/W pullback lemmas. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

def smallMassVolterraIncomingDerivativeConstant (K : ℝ) : ℝ :=
  2*((16/3:ℝ)*Real.sqrt K+(32/3:ℝ)*Real.sqrt 2*Real.sqrt (3*(1+K))+
    (1/5:ℝ)*((32/3:ℝ)*Real.sqrt K+16*Real.sqrt 2*Real.sqrt (3*(1+K))))

theorem smallMassVolterraIncomingDerivativeConstant_pos {K : ℝ} (hK : 1 ≤ K) :
    0 < smallMassVolterraIncomingDerivativeConstant K := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hSqrt : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  dsimp [smallMassVolterraIncomingDerivativeConstant]
  positivity

private theorem incoming_error_constant_factorization {K E : ℝ}
    (hK : 0 ≤ K) (hE : 0 ≤ E) :
    (16/3:ℝ)*Real.sqrt (K*E)+
      (32/3:ℝ)*Real.sqrt 2*Real.sqrt (3*(1+K)*E)+
      (1/5:ℝ)*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)) =
      (smallMassVolterraIncomingDerivativeConstant K/2)*Real.sqrt E := by
  have hA : 0 ≤ 3*(1+K) := by positivity
  simp only [Real.sqrt_mul hK,Real.sqrt_mul hA]
  dsimp [smallMassVolterraIncomingDerivativeConstant]
  ring

private theorem incoming_half_rate_division {a b c z d Q : ℝ}
    (hHalf : (1:ℝ)/2 ≤ d) (hQ : 0 ≤ Q)
    (hBound : |a-b+c*z| ≤ Q) :
    |a/d-b/d-c*(-z/d)| ≤ 2*Q := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hHalf
  calc
    |a/d-b/d-c*(-z/d)| = |(a-b+c*z)/d| := by
      congr 1
      field_simp
      ring
    _ = |a-b+c*z|/d := by rw [abs_div,abs_of_pos hd]
    _ ≤ Q/d := div_le_div_of_nonneg_right hBound hd.le
    _ ≤ 2*Q := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hHalf,hQ]

theorem source_smallMassVolterraRegion_incoming_radial_error_bound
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
    let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let We := closedRegionContinuousExtension
      (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
    let d := radiusCylinderIncomingRate F C
      (radiusCylinderOutgoingTimeInverse F C s)
      (radiusCylinderIncomingTimeInverse F C t)
    |radiusCylinderChartShiftedScalarT F C c s t/d-
        radiusCylinderChartRadialBoundary F C c t/d-
        radiusCylinderBoundaryCoefficient F C c s*
          (-(∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t))/d)| ≤
      smallMassVolterraIncomingDerivativeConstant K*M*Real.sqrt E*
        (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let W := smallMassVolterraUnitResolvent hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let We := closedRegionContinuousExtension
    (smallMassVolterraRegion_isCompact hSource hC hK).isClosed W
  let d := radiusCylinderIncomingRate F C
    (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)
  let r := radiusCylinderChartRadius F C s t
  let Ck := smallMassVolterraIncomingDerivativeConstant K
  let z := ∫ σ in t..s, radiusCylinderChartWavePotential F C σ t*We (σ,t)
  let a := radiusCylinderChartShiftedScalarT F C c s t
  let b := radiusCylinderChartRadialBoundary F C c t
  let charge := radiusCylinderBoundaryCoefficient F C c s
  change |a/d-b/d-charge*(-z/d)| ≤ Ck*M*Real.sqrt E*r^(-(3:ℝ)/2)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hT : 0 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hBudgetE := radiusCylinder_chartObservation_partial_radial_budget hSource hC c
    ⟨hT,le_rfl⟩
  have hE : 0 ≤ E := (intervalIntegral.integral_nonneg hT
    (fun σ _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c σ))).trans hBudgetE
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC s t).mp hp.1
  have hRates := source_radiusCylinder_small_observation_weak_chart_rates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp.1
    (hp.2.1.trans hChart.2.2) hp.2.2
  have hHalf : (1:ℝ)/2 ≤ d := hRates.2.2.2.2.1
  have hRaw := source_smallMassVolterraRegion_incoming_error_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change |a-b+charge*z| ≤ M*((16/3:ℝ)*Real.sqrt (K*E)+
    (32/3:ℝ)*Real.sqrt 2*Real.sqrt (3*(1+K)*E)+
    (1/5:ℝ)*((32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)))*
      r^(-(3:ℝ)/2) at hRaw
  rw [incoming_error_constant_factorization (zero_le_one.trans hK) hE] at hRaw
  have hCk : 0 ≤ Ck := (smallMassVolterraIncomingDerivativeConstant_pos hK).le
  have hQ : 0 ≤ M*((Ck/2)*Real.sqrt E)*r^(-(3:ℝ)/2) :=
    mul_nonneg (mul_nonneg hM.le (mul_nonneg (div_nonneg hCk (by norm_num))
      (Real.sqrt_nonneg E))) (Real.rpow_nonneg ((mul_pos (by norm_num : (0:ℝ)<32) hM).trans_le hp.2.2).le _)
  have hResult := incoming_half_rate_division hHalf hQ hRaw
  convert hResult using 1 <;> ring

end ExtensionPrinciple.Proofs
