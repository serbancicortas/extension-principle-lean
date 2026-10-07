import ExtensionPrinciple.Proofs.Collar
import ExtensionPrinciple.Proofs.ThresholdCollarGap
import ExtensionPrinciple.Proofs.ThresholdCollarLogBudget
import ExtensionPrinciple.Proofs.ThresholdCollarArrivalBudget
import ExtensionPrinciple.Proofs.ThresholdDeficitScale
import Mathlib.Tactic

/-! The actual preliminary total-flux contradiction, latest TeX1047–1083.
The collar gap, exponent, deficit, arrival and mass margin are proved
internally. The duration condition is the local budget discharged by the
paper's chosen Cepsilon; no root premise is added. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem collar_mass_ratio_identity (M δ : ℝ) (hM : M ≠ 0)
    (hOne : 1+δ ≠ 0) :
    2*((1-δ)*M)/(2*M*(1+δ)) = (1-δ)/(1+δ) := by
  field_simp [hM,hOne]

theorem source_radiusCylinder_preliminary_total_flux_lower_bound
    {ui κ K ε : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hε : 0 < ε)
    (hLower : ε ≤ 2*Internal.boundaryTrace C F.m C.a0/C.radius)
    (hUpper : 2*Internal.boundaryTrace C F.m C.a0/C.radius ≤ 1-κ)
    (hDuration : (1+Real.log (2/(ε*(κ/8))))*C.radius ≤
      Internal.boundaryDuration F C C.a0 C.a1) :
    thresholdPreliminaryFluxConstant (κ/8)*ε^2*Internal.boundaryTrace C F.m C.a0 <
      radiusCylinderIncomingFluxTotal F C+radiusCylinderOutgoingFluxTotal F C := by
  let δ := κ/8
  let c0 := thresholdPreliminaryFluxConstant δ
  let M := Internal.boundaryTrace C F.m C.a0
  let I := radiusCylinderIncomingFluxTotal F C
  let O := radiusCylinderOutgoingFluxTotal F C
  let L := C.radius
  let b := 2*M*(1+δ)
  let d := 1-2*(M+I)/b
  let H := ∫ x in b..L, collarCoefficientKernel (M+I) L x
  have hδ : 0 < δ := div_pos hκ (by norm_num)
  have hConstants := threshold_preliminary_flux_constant_bounds hδ
  have hc0 : 0 < c0 := hConstants.1
  have hcκ : c0 ≤ κ/16 := by
    calc
      c0 ≤ δ/2 := hConstants.2.1
      _ = κ/16 := by dsimp [δ]; ring
  have hTotals := radiusCylinder_boundaryMass_cumulative_bounds hSource hC
  have hI : 0 ≤ I := hTotals.1
  have hO : 0 ≤ O := hTotals.2.1
  have hL : 0 < L := hC.2.1
  by_contra hn
  have hSmall : I+O ≤ c0*ε^2*M := le_of_not_gt hn
  obtain ⟨hM,hεLt,_hκLt,hbLt,hGap,hMargin⟩ :=
    threshold_collar_radius_gap hκ hε hL hc0.le hLower hUpper hI hO hcκ hSmall
  have hεSq : ε^2 ≤ 1 := by nlinarith only [hε,hεLt]
  have hICap : I ≤ c0*M := by
    calc
      I ≤ I+O := le_add_of_nonneg_right hO
      _ ≤ c0*ε^2*M := hSmall
      _ ≤ c0*1*M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεSq hc0.le) hM.le
      _ = c0*M := by ring
  have hMass : ε*L ≤ 2*M := (le_div_iff₀ hL).mp hLower
  have hH : H ≤ 2*Real.log (2/(ε*δ))+4/δ+2 :=
    threshold_collar_log_budget hδ hε hM hL hI hConstants.2.1 hICap hMass hbLt.le
  have hb : 0 < b := by dsimp [b]; positivity
  have hCap : 0 ≤ M+I := add_nonneg hM.le hI
  have hDUpper : d ≤ 1 := by
    dsimp [d]
    exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) hCap) hb.le)
  have hDLower : δ/(2*(1+δ)) ≤ d := hMargin
  have hScale := threshold_collar_deficit_scale hδ hε hεLt.le hI hO hDUpper hDLower hH
  have hDeficit : collarDeficitBudget F C b+O ≤ δ*M := by
    change Real.exp H*(I+(2/d-1)*O)+O ≤ _
    calc
      _ ≤ thresholdCollarDeficitConstant δ/ε^2*(I+O) := hScale
      _ ≤ thresholdCollarDeficitConstant δ/ε^2*(c0*ε^2*M) :=
        mul_le_mul_of_nonneg_left hSmall (by
          have hPos := (threshold_collar_exponential_scale hε hδ hH).1
          unfold thresholdCollarDeficitConstant
          positivity)
      _ = (thresholdCollarDeficitConstant δ*c0)*M := by
        field_simp [ne_of_gt hε]
      _ ≤ δ*M := mul_le_mul_of_nonneg_right hConstants.2.2 hM.le
  have hGapStrict : 2*radiusCylinderIncomingMassCap F C < b := by
    change 2*(M+I) < b
    have hPositive := mul_pos hδ hM
    change δ*M ≤ b-2*(M+I) at hGap
    linarith only [hGap,hPositive]
  have hArrival := threshold_collar_arrival_budget hδ hε hM hL hI hGap hbLt.le hMass
  have hBudget : (C.radius-b)+2*radiusCylinderIncomingMassCap F C*
      Real.log ((C.radius-2*radiusCylinderIncomingMassCap F C)/
        (b-2*radiusCylinderIncomingMassCap F C)) ≤
      Internal.boundaryDuration F C C.a0 C.a1 := hArrival.trans hDuration
  obtain ⟨u,hu,hOff,hPoint,hRadius,_hTime,hDeficits⟩ :=
    source_radiusCylinder_collar_transport_and_deficit hSource hC hGapStrict hbLt hBudget
  have hMassAt := (hDeficits u ⟨hu.1,le_rfl⟩).2
  change M-collarDeficitBudget F C b-O ≤ F.m u (C.boundary C.a0) at hMassAt
  have hMassLower : (1-δ)*M ≤ F.m u (C.boundary C.a0) := by
    linarith only [hMassAt,hDeficit]
  have hMuMargin := hGeometry.1 (u,C.boundary C.a0) hPoint
  have huv : u < C.boundary C.a0 := hOff.2
  simp only [mu,ite_eq_right (ne_of_lt huv)] at hMuMargin
  rw [hRadius] at hMuMargin
  have hMassRatio := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hMassLower (by norm_num : (0:ℝ) ≤ 2)) hb.le
  have hRatioIdentity : 2*((1-δ)*M)/b = (1-δ)/(1+δ) := by
    exact collar_mass_ratio_identity M δ (ne_of_gt hM)
      (ne_of_gt (by positivity : (0:ℝ)<1+δ))
  rw [hRatioIdentity] at hMassRatio
  have hDifference : 1-(1-δ)/(1+δ)=2*δ/(1+δ) := by
    field_simp [ne_of_gt (by positivity : (0:ℝ)<1+δ)]
    ring
  have hImpossible : 2*δ/(1+δ) < κ := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<1+δ)).mpr
    dsimp [δ]
    nlinarith only [hκ,sq_nonneg κ]
  have hUpperMargin : κ ≤ 2*δ/(1+δ) := by
    calc
      κ ≤ 1-2*F.m u (C.boundary C.a0)/b := hMuMargin
      _ ≤ 1-(1-δ)/(1+δ) := sub_le_sub_left hMassRatio 1
      _ = 2*δ/(1+δ) := hDifference
  exact (not_le_of_gt hImpossible) hUpperMargin

end ExtensionPrinciple.Proofs
