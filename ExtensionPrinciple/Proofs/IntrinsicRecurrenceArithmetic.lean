import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Ordinary arithmetic for the intrinsic-energy recurrence, latest TeX
1645–1661. The balance, observation lower bound, and work estimate are
explicit arithmetic inputs here; source consumers must prove them from the
actual boundary identities and estimates. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Weighted Young inequality with the coefficients used in the intrinsic
energy recurrence. -/
theorem intrinsic_work_weighted_young
    {L Q₀ V δ : ℝ}
    (hL : 0 ≤ L) (hQ₀ : 0 ≤ Q₀) (hV : 0 ≤ V) (hδ : 0 < δ) :
    Real.sqrt (2*L*Q₀)*V ≤ δ/4*Q₀+(2/δ)*L*V^2 := by
  let α : ℝ := δ/4*Q₀
  let β : ℝ := (2/δ)*L
  let x : ℝ := Real.sqrt α
  let y : ℝ := Real.sqrt β*V
  have hα : 0 ≤ α := by
    dsimp [α]
    exact mul_nonneg (div_nonneg hδ.le (by norm_num)) hQ₀
  have hβ : 0 ≤ β := by
    dsimp [β]
    exact mul_nonneg (div_nonneg (by norm_num) hδ.le) hL
  have hxSq : x^2=α := by
    dsimp [x]
    exact Real.sq_sqrt hα
  have hySq : y^2=β*V^2 := by
    dsimp [y]
    rw [mul_pow,Real.sq_sqrt hβ]
  have hAlphaBeta : α*β=(2*L*Q₀)/4 := by
    dsimp [α,β]
    field_simp [ne_of_gt hδ]
    <;> ring
  have hRootProduct : 2*Real.sqrt α*Real.sqrt β=Real.sqrt (2*L*Q₀) := by
    have hNumerator : 0 ≤ 2*L*Q₀ :=
      mul_nonneg (mul_nonneg (by norm_num) hL) hQ₀
    have hSqrtFour : Real.sqrt (4:ℝ)=2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      norm_num
    calc
      2*Real.sqrt α*Real.sqrt β=2*Real.sqrt (α*β) := by
        rw [mul_assoc,← Real.sqrt_mul hα]
      _=Real.sqrt (2*L*Q₀) := by
        rw [hAlphaBeta,Real.sqrt_div hNumerator]
        rw [hSqrtFour]
        ring
  have hCross : 2*x*y=Real.sqrt (2*L*Q₀)*V := by
    dsimp [x,y]
    calc
      2*Real.sqrt α*(Real.sqrt β*V)=(2*Real.sqrt α*Real.sqrt β)*V := by ring
      _=Real.sqrt (2*L*Q₀)*V := by rw [hRootProduct]
  have hSquare : 0 ≤ (x-y)^2 := sq_nonneg (x-y)
  have hYoung : 2*x*y≤x^2+y^2 := by nlinarith only [hSquare]
  calc
    Real.sqrt (2*L*Q₀)*V=2*x*y := hCross.symm
    _≤x^2+y^2 := hYoung
    _=δ/4*Q₀+(2/δ)*L*V^2 := by
      rw [hxSq,hySq]

/-- Algebraic recurrence step from the literal numerical balance, observation
lower bound, and work bound. The constants have the paper's exact
q = 1-δ/4 and C = 1+H/2+2/δ dependence. -/
theorem intrinsic_energy_recurrence_arithmetic
    {Q₀ Q₁ L V δ H work flux : ℝ}
    (hL : 0 ≤ L) (hQ₀ : 0 ≤ Q₀) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hδle : δ ≤ 1) (hH : 0 < H)
    (hBalance : Q₁-Q₀=work-flux/2)
    (hObservation : δ*Q₀≤flux+H*L*V^2)
    (hWork : |work|≤Real.sqrt (2*L*Q₀)*V+L*V^2) :
    0<1-δ/4 ∧
    1-δ/4<1 ∧
    0<1+H/2+2/δ ∧
    Q₁≤(1-δ/4)*Q₀+(1+H/2+2/δ)*L*V^2 := by
  have hFluxLower : δ*Q₀-H*L*V^2≤flux := by
    linarith only [hObservation]
  have hWorkYoung := intrinsic_work_weighted_young hL hQ₀ hV hδ
  have hCore :
      Q₁≤Q₀+(Real.sqrt (2*L*Q₀)*V+L*V^2)-(δ*Q₀-H*L*V^2)/2 := by
    nlinarith only [hBalance,hFluxLower,hWork,le_abs_self work]
  have hExpanded :
      Q₁≤Q₀+δ/4*Q₀+(2/δ)*L*V^2+L*V^2-δ*Q₀/2+H*L*V^2/2 := by
    nlinarith only [hCore,hWorkYoung]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [hδle]
  · linarith only [hδ]
  · positivity
  · calc
      Q₁≤Q₀+δ/4*Q₀+(2/δ)*L*V^2+L*V^2-δ*Q₀/2+H*L*V^2/2 :=
        hExpanded
      _=(1-δ/4)*Q₀+(1+H/2+2/δ)*L*V^2 := by ring

end ExtensionPrinciple.Proofs
