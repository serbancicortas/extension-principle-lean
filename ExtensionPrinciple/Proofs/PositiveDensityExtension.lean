import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! An explicit positive C1 extension to an earlier half-line.

Source: latest TeX 824–850. The exponential rate is the actual one-sided
derivative of the supplied C1 function at the joining point, divided by its
positive value there. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology
open scoped ContDiff

/-- Concrete earlier extension with matching value and first derivative at
`a`; to the right of `a` it is the original function. -/
def positiveDensityExtension (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < a then
    f a * Real.exp ((derivWithin f (Set.Icc a b) a / f a) * (x - a))
  else f x

/-- The explicit exponential extension agrees with the datum on its interval,
stays strictly positive on the earlier half-line, and is C1 on that half-line.
No extension or matching-jet premise is assumed. -/
theorem positiveDensityExtension_properties {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Set.Icc a b))
    (hpositive : ∀ x ∈ Set.Icc a b, 0 < f x) :
    (∀ x ∈ Set.Icc a b, positiveDensityExtension a b f x = f x) ∧
    (∀ x ∈ Set.Iic b, 0 < positiveDensityExtension a b f x) ∧
    ContDiffOn ℝ 1 (positiveDensityExtension a b f) (Set.Iic b) := by
  let I := Set.Icc a b
  let S := Set.Iic b
  let k : ℝ := derivWithin f I a / f a
  let e : ℝ → ℝ := fun x => f a * Real.exp (k * (x - a))
  let de : ℝ → ℝ := fun x => f a * Real.exp (k * (x - a)) * k
  let d : ℝ → ℝ := fun x => if x < a then de x else derivWithin f I x
  have hfa : 0 < f a := hpositive a ⟨le_rfl, hab.le⟩
  have hMatch : f a * k = derivWithin f I a := by
    dsimp [k]
    field_simp [ne_of_gt hfa]
  have hExpLinear : ∀ x, HasDerivAt (fun y => k * (y - a)) k x := by
    intro x
    simpa [mul_comm] using (HasDerivAt.const_mul k ((hasDerivAt_id x).sub_const a))
  have hExp : ∀ x, HasDerivAt e (de x) x := by
    intro x
    have h := HasDerivAt.comp (h := fun y : ℝ => k*(y-a)) (x := x) (hh₂ := Real.hasDerivAt_exp (k * (x - a))) (hh := hExpLinear x)
    simpa [e, de, mul_assoc] using HasDerivAt.const_mul (f a) h
  have hExpAtA : HasDerivAt e (derivWithin f I a) a := by
    have h := hExp a
    have hCoeff : de a = derivWithin f I a := by
      dsimp [de, k]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      exact hMatch
    exact h.congr_deriv hCoeff
  have hEValueA : e a = f a := by
    simp [e]

  have hSourceDerivative : ∀ x ∈ I,
      HasDerivWithinAt f (derivWithin f I x) I x := by
    intro x hx
    exact (hf x hx).differentiableWithinAt one_ne_zero |>.hasDerivWithinAt
  have hSourceDerivativeContinuous : ContinuousOn (derivWithin f I) I :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).1 hf |>.2

  have hDLeftEq : ∀ x ∈ Set.Iic a, d x = de x := by
    intro x hx
    by_cases hxa : x < a
    · simp [d, hxa]
    · have hEq : x = a := le_antisymm hx (le_of_not_gt hxa)
      subst x
      simp [d, hEValueA, hMatch, de]
  have hDRightEq : ∀ x ∈ I, d x = derivWithin f I x := by
    intro x hx
    have hxa : ¬ x < a := not_lt.mpr hx.1
    simp [d, hxa]
  have hDeContinuous : ContinuousOn de (Set.Iic a) := by
    exact (by fun_prop : Continuous de).continuousOn
  have hDLeftContinuous : ContinuousOn d (Set.Iic a) :=
    hDeContinuous.congr hDLeftEq
  have hDRightContinuous : ContinuousOn d I :=
    hSourceDerivativeContinuous.congr (fun x hx => hDRightEq x hx)
  have hUnion : Set.Iic a ∪ I = Set.Iic b := by
    ext x
    change (x ≤ a ∨ (a ≤ x ∧ x ≤ b)) ↔ x ≤ b
    constructor
    · rintro (hx | hx)
      · exact hx.trans hab.le
      · exact hx.2
    · intro hx
      by_cases hxa : x ≤ a
      · exact Or.inl hxa
      · exact Or.inr ⟨(lt_of_not_ge hxa).le,hx⟩
  have hDContinuous : ContinuousOn d S := by
    change ContinuousOn d (Set.Iic b)
    rw [← hUnion]
    exact hDLeftContinuous.union_of_isClosed hDRightContinuous
      isClosed_Iic isClosed_Icc

  have hExtensionDerivative : ∀ x ∈ S,
      HasDerivWithinAt (positiveDensityExtension a b f) (d x) S x := by
    intro x hxS
    by_cases hxa : x < a
    · have heq : positiveDensityExtension a b f =ᶠ[𝓝 x] e := by
        filter_upwards [Iio_mem_nhds hxa] with y hy
        change y < a at hy
        simp [positiveDensityExtension, e, k, I, hy]
      have hAt := (hExp x).congr_of_eventuallyEq heq
      have hAt' : HasDerivAt (positiveDensityExtension a b f) (d x) x := by
        exact hAt.congr_deriv (by simp [d, hxa, de])
      exact hAt'.hasDerivWithinAt
    · have hax : a ≤ x := le_of_not_gt hxa
      by_cases hEqA : x = a
      · subst x
        have hLeftValue : ∀ y ∈ Set.Iic a,
            positiveDensityExtension a b f y = e y := by
          intro y hy
          by_cases hya : y < a
          · simp [positiveDensityExtension, e, k, I, hya]
          · have hyEq : y = a := le_antisymm hy (le_of_not_gt hya)
            subst y
            simpa only [positiveDensityExtension, if_neg (lt_irrefl a)] using hEValueA.symm
        have hLeft : HasDerivWithinAt (positiveDensityExtension a b f)
            (derivWithin f I a) (Set.Iic a) a :=
          (hExpAtA.hasDerivWithinAt).congr hLeftValue
            (hLeftValue a (Set.mem_Iic.mpr (le_refl a)))
        have hSourceAtA := hSourceDerivative a ⟨le_rfl, hab.le⟩
        have hSourceInter : HasDerivWithinAt f (derivWithin f I a)
            (Set.Ici a ∩ Set.Iic b) a := by
          have hSets : Set.Ici a ∩ Set.Iic b = I := by
            ext y
            simp only [I, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic, Set.mem_Icc]
          rw [hSets]
          exact hSourceAtA
        have hSourceRight :=
          (hasDerivWithinAt_inter (s := Set.Ici a) (t := Set.Iic b)
            (Iic_mem_nhds hab)).mp hSourceInter
        have hRightValue : ∀ y ∈ Set.Ici a,
            positiveDensityExtension a b f y = f y := by
          intro y hy
          simp [positiveDensityExtension, not_lt.mpr (Set.mem_Ici.mp hy)]
        have hRight : HasDerivWithinAt (positiveDensityExtension a b f)
            (derivWithin f I a) (Set.Ici a) a :=
          hSourceRight.congr hRightValue
            (hRightValue a (Set.mem_Ici.mpr (le_refl a)))
        have hAll := hLeft.union hRight
        have hUnionAll : Set.Iic a ∪ Set.Ici a = Set.univ := by
          ext y
          simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
          exact le_total y a
        have hAt : HasDerivAt (positiveDensityExtension a b f)
            (derivWithin f I a) a := by
          have hWithinUniv : HasDerivWithinAt
              (positiveDensityExtension a b f) (derivWithin f I a) Set.univ a := by
            simpa [hUnionAll] using hAll
          exact hWithinUniv.hasDerivAt Filter.univ_mem
        have hAtS := hAt.hasDerivWithinAt (s := S)
        simpa [d, hMatch] using hAtS
      · have hxa : a < x := lt_of_le_of_ne hax (Ne.symm hEqA)
        have hxI : x ∈ I := ⟨hax, hxS⟩
        have hSourceInter : HasDerivWithinAt f (derivWithin f I x)
            (S ∩ Set.Ici a) x := by
          have hSets : S ∩ Set.Ici a = I := by
            ext y
            simp only [S, I, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc, and_comm]
          rw [hSets]
          exact hSourceDerivative x hxI
        have hSourceWithin :=
          (hasDerivWithinAt_inter (s := S) (t := Set.Ici a)
            (Ici_mem_nhds hxa)).mp hSourceInter
        have hEqualWithin : positiveDensityExtension a b f =ᶠ[𝓝[S] x] f := by
          have hEventually : ∀ᶠ y in 𝓝[S] x, y ∈ Set.Ici a :=
            mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hxa)
          filter_upwards [hEventually] with y hy
          simp [positiveDensityExtension, not_lt.mpr (Set.mem_Ici.mp hy)]
        have hPointEq : positiveDensityExtension a b f x = f x := by
          simp [positiveDensityExtension, not_lt.mpr hax]
        have hGWithin := hSourceWithin.congr_of_eventuallyEq hEqualWithin hPointEq
        simpa [d, not_lt.mpr hax] using hGWithin

  have hDerivativeEq : ∀ x ∈ S,
      derivWithin (positiveDensityExtension a b f) S x = d x := by
    intro x hx
    exact (hExtensionDerivative x hx).derivWithin (uniqueDiffOn_Iic b x hx)
  have hC1 : ContDiffOn ℝ 1 (positiveDensityExtension a b f) S := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Iic b)).2
    refine ⟨?_, ?_⟩
    · exact fun x hx => (hExtensionDerivative x hx).differentiableWithinAt
    · exact hDContinuous.congr (fun x hx => hDerivativeEq x hx)

  have hAgrees : ∀ x ∈ I, positiveDensityExtension a b f x = f x := by
    intro x hx
    simp [positiveDensityExtension, not_lt.mpr hx.1]
  have hPositive : ∀ x ∈ S, 0 < positiveDensityExtension a b f x := by
    intro x hx
    by_cases hxa : x < a
    · have hExpPositive : 0 < Real.exp (k * (x - a)) := Real.exp_pos _
      simpa [positiveDensityExtension, hxa] using mul_pos hfa hExpPositive
    · have hxI : x ∈ I := ⟨le_of_not_gt hxa, hx⟩
      simpa [positiveDensityExtension, hxa] using hpositive x hxI
  exact ⟨hAgrees, hPositive, hC1⟩

end ExtensionPrinciple.Proofs
