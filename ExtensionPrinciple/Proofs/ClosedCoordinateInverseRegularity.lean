import ExtensionPrinciple.Proofs.ClosedCoordinateInverseDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Closed-endpoint reciprocal derivative bridge, source TeX824–850.
All generic coordinate premises are internally produced for the actual chart. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology
open scoped ContDiff

/-- The actual inverse is C1 on its closed image, with reciprocal derivative
through both endpoints. No extension of the original coordinate is assumed. -/
theorem closedIntervalCoordinateInverse_calculus
    {a b : ℝ} {f d : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b))
    (hDeriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (hd : ContinuousOn d (Set.Icc a b))
    (hNonzero : ∀ x ∈ Set.Icc a b, d x ≠ 0) :
    (∀ y ∈ Set.Icc (f a) (f b),
      HasDerivWithinAt (closedIntervalCoordinateInverse a b f)
        (d (closedIntervalCoordinateInverse a b f y))⁻¹
        (Set.Icc (f a) (f b)) y) ∧
    ContDiffOn ℝ 1 (closedIntervalCoordinateInverse a b f) (Set.Icc (f a) (f b)) := by
  let A := f a
  let B := f b
  let inv := closedIntervalCoordinateInverse a b f
  let g := fun y => (d (inv y))⁻¹
  let G := fun y => ContinuousLinearMap.toSpanSingleton ℝ (g y)
  have hAB : A < B := hStrict ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  have hClosure : closure (Set.Ioo A B) = Set.Icc A B := closure_Ioo hAB.ne
  have hCont := closedIntervalCoordinateInverse_continuousOn hab hf hStrict
  have hMap := (closedIntervalCoordinateInverse_properties hab hf hStrict).2.1
  have hg : ContinuousOn g (Set.Icc A B) :=
    (hd.comp hCont hMap).inv₀ (fun y hy => hNonzero _ (hMap y hy))
  have hG : ContinuousOn G (Set.Icc A B) :=
    Continuous.comp_continuousOn'
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous hg
  have hInterior (y : ℝ) (hy : y ∈ Set.Ioo A B) :=
    closedIntervalCoordinateInverse_hasDerivAt_interior hab hf hStrict hDeriv hNonzero hy
  have hDiff : DifferentiableOn ℝ inv (Set.Ioo A B) := by
    intro y hy
    exact (hInterior y hy).2.differentiableAt.differentiableWithinAt
  have hContinuous : ∀ y ∈ closure (Set.Ioo A B), ContinuousWithinAt inv (Set.Ioo A B) y := by
    intro y hy
    rw [hClosure] at hy
    exact (hCont y hy).mono Set.Ioo_subset_Icc_self
  have hWithin : ∀ y ∈ Set.Icc A B, HasDerivWithinAt inv (g y) (Set.Icc A B) y := by
    intro y hy
    have hLimit : Tendsto (fun x => fderiv ℝ inv x) (𝓝[Set.Ioo A B] y) (𝓝 (G y)) := by
      have hEq : (fun x => fderiv ℝ inv x) =ᶠ[𝓝[Set.Ioo A B] y] G := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hInterior x hx).2.hasFDerivAt.fderiv
      rw [tendsto_congr' hEq]
      exact (hG y hy).mono Set.Ioo_subset_Icc_self
    have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hDiff
      (convex_Ioo A B) isOpen_Ioo hContinuous hLimit
    rw [hClosure] at h
    simpa [G,ContinuousLinearMap.toSpanSingleton_apply] using h.hasDerivWithinAt
  refine ⟨hWithin,?_⟩
  have hidx : (0 : ℕ∞ω)+1 = 1 := by norm_num
  rw [←hidx,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    (uniqueDiffOn_Icc hAB)]
  refine ⟨?_,⟨G,contDiffOn_zero.mpr hG,?_⟩⟩
  · intro h
    norm_num at h
  · intro y hy
    exact (hWithin y hy).hasFDerivWithinAt

end ExtensionPrinciple.Proofs
