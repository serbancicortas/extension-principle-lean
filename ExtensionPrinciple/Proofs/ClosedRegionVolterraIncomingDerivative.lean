import ExtensionPrinciple.Proofs.ContinuousVolterraIncomingDerivative
import ExtensionPrinciple.Proofs.ClosedRegionContinuousExtension

/-! Transfer of the incoming FTC identity to certified closed slices,
latest TeX1307–1312. A continuous extension of an ordinary integrand is
compared only at certified integration points. The integral equation is
generic solution data, to be discharged by the constructed source W. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem closedRegion_volterra_solution_incoming_derivative
    {S : Set Point} (hClosed : IsClosed S) {H g : Point → ℝ} {c : ℝ}
    (hH : ContinuousOn H S)
    (hOrder : ∀ p ∈ S, p.2 ≤ p.1)
    (hPoints : ∀ p ∈ S, ∀ σ ∈ Set.Icc p.2 p.1,
      ∀ z ∈ Set.Icc p.2 σ, (σ,z) ∈ S)
    (hEquation : ∀ p ∈ S,
      g p = c + sidewaysVolterraOperator (fun _ => 1) H p.1 p.2)
    {p : Point} (hp : p ∈ S) :
    HasDerivWithinAt (fun x => g (p.1,x))
      (-(∫ σ in p.2..p.1, H (σ,p.2))) {x | (p.1,x) ∈ S} p.2 := by
  let fH : C(S,ℝ) := ⟨fun x => H x.1, continuousOn_iff_continuous_restrict.mp hH⟩
  let He := closedRegionContinuousExtension hClosed fH
  have hAgree : ∀ q ∈ S, He q = H q := by
    intro q hq
    exact closedRegionContinuousExtension_apply_eq hClosed fH q hq
  have hIntegralAgree : ∀ q ∈ S,
      sidewaysVolterraOperator (fun _ => 1) H q.1 q.2 =
        sidewaysVolterraOperator He (fun _ => 1) q.1 q.2 := by
    intro q hq
    unfold sidewaysVolterraOperator
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le (hOrder q hq)] at hσ
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le hσ.1] at hz
    simpa only [one_mul,mul_one] using (hAgree (σ,z) (hPoints q hq σ hσ z hz)).symm
  have hInner : (∫ σ in p.2..p.1, He (σ,p.2)) =
      ∫ σ in p.2..p.1, H (σ,p.2) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le (hOrder p hp)] at hσ
    exact hAgree (σ,p.2) (hPoints p hp σ hσ p.2 ⟨le_rfl,hσ.1⟩)
  have hDerivative : HasDerivWithinAt
      (fun x => c + sidewaysVolterraOperator He (fun _ => 1) p.1 x)
      (-(∫ σ in p.2..p.1, H (σ,p.2))) (Set.Iic p.1) p.2 := by
    have hFTC := continuous_sidewaysVolterraOperator_hasDerivWithinAt_incoming
      He.continuous (continuous_const : Continuous (fun _ : Point => (1:ℝ))) (hOrder p hp)
    have hAdd := (hasDerivAt_const p.2 c).hasDerivWithinAt.add hFTC
    convert hAdd using 1 <;> simp only [zero_add,mul_one,hInner]
  have hSubset : {x : ℝ | (p.1,x) ∈ S} ⊆ Set.Iic p.1 :=
    fun x hx => hOrder (p.1,x) hx
  apply (hDerivative.mono hSubset).congr_of_mem
  · intro x hx
    have hEq := hEquation (p.1,x) hx
    rw [hIntegralAgree (p.1,x) hx] at hEq
    exact hEq
  · exact hp

end ExtensionPrinciple.Proofs
