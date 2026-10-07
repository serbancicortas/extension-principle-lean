import ExtensionPrinciple.Proofs.ThresholdDurationOrder
import ExtensionPrinciple.Proofs.ThresholdScaleOrderCore

/-! Joint quantitative orders for the literal thresholds, latest
TeX1039–1043,1085–1090. The coefficient is fixed before epsilon and before
all field/cylinder data; the algebraic producer premises are discharged here. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- One explicit fixed coefficient for both logarithmic threshold orders. -/
def thresholdObservationOrderCoefficient (δ c0 K : ℝ) : ℝ :=
  let B := thresholdDurationOrderCoefficient δ K
  max B (max (max (1536*K*B/c0) (16*(1+6*B^2)/c0)) K)

theorem thresholdObservationConstants_quantitative_orders
    {δ c0 K : ℝ} (hδ : 0 < δ) (hc0 : 0 < c0) (hK : 1 ≤ K) :
    let C := thresholdObservationOrderCoefficient δ c0 K
    0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      let D := thresholdObservationDuration δ K ε
      let η := thresholdObservationAmplitude c0 ε D
      D ≤ C*(1+|Real.log ε|) ∧
        ε^3/(C*(1+|Real.log ε|)^2) ≤ thresholdObservationScale c0 ε K D η := by
  dsimp only
  let B := thresholdDurationOrderCoefficient δ K
  let p := 1536*K*B/c0
  let q := 16*(1+6*B^2)/c0
  let C := thresholdObservationOrderCoefficient δ c0 K
  have hB : 0 < B := (thresholdObservationDuration_log_growth hδ hK (by norm_num : (0:ℝ)<1)).1
  have hBC : B ≤ C := le_max_left _ _
  have hMiddle : max p q ≤ max (max p q) K := le_max_left _ _
  have hUpper : max (max p q) K ≤ C := le_max_right _ _
  have hpC : p ≤ C := (le_max_left _ _).trans (hMiddle.trans hUpper)
  have hqC : q ≤ C := (le_max_right _ _).trans (hMiddle.trans hUpper)
  have hKC : K ≤ C := (le_max_right _ _).trans hUpper
  have hC : 0 < C := hB.trans_le hBC
  refine ⟨hC,?_⟩
  intro ε hε hεOne
  let D := thresholdObservationDuration δ K ε
  let η := thresholdObservationAmplitude c0 ε D
  let x := 1+|Real.log ε|
  have hx : 1 ≤ x := le_add_of_nonneg_right (abs_nonneg _)
  have hxNonneg : 0 ≤ x := zero_le_one.trans hx
  have hDUpper : D ≤ B*x := (thresholdObservationDuration_log_growth hδ hK hε).2.2
  obtain ⟨_hProduct,hD,_hD2,_hDK,_hLog,_hEta,hEtaSq,_he,_he1,_he2,_he3⟩ :=
    thresholdObservationConstants_properties hδ hc0 hK hε
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨hDUpper.trans (mul_le_mul_of_nonneg_right hBC hxNonneg),?_⟩
  exact thresholdObservationScale_lower_bound_core hε hεOne.le hx hB hD hDUpper
    hc0 hKpos hC hEtaSq hKC hpC hqC

end ExtensionPrinciple.Proofs
