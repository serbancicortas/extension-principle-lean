import ExtensionPrinciple.Proofs.CoordinateInverseIntegralTransport
import ExtensionPrinciple.Proofs.CoordinateVariationTransport

/-! Restriction of one certified global characteristic coordinate to ordered
subintervals, source TeX801–850 and 1199–1211. These generic calculus facts
retain the same global inverse throughout; source consumers discharge their
continuity and derivative premises on each actual interval. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem closedIntervalCoordinateInverse_eq_global_on_subinterval
    {A B a b : ℝ} {f : ℝ → ℝ}
    (hAB : A < B) (hA : a ∈ Set.Icc A B) (hB : b ∈ Set.Icc A B)
    (hab : a < b) (hf : ContinuousOn f (Set.Icc A B))
    (hStrict : StrictMonoOn f (Set.Icc A B)) {y : ℝ}
    (hy : y ∈ Set.Icc (f a) (f b)) :
    closedIntervalCoordinateInverse a b f y =
      closedIntervalCoordinateInverse A B f y := by
  have hGlobal := closedIntervalCoordinateInverse_properties hAB hf hStrict
  have haF : f A ≤ f a := hStrict.monotoneOn ⟨le_rfl, hAB.le⟩ hA hA.1
  have hbF : f b ≤ f B := hStrict.monotoneOn hB ⟨hAB.le, le_rfl⟩ hB.2
  have hyGlobal : y ∈ Set.Icc (f A) (f B) :=
    ⟨haF.trans hy.1, hy.2.trans hbF⟩
  have hSub : Set.Icc a b ⊆ Set.Icc A B := by
    intro x hx
    exact ⟨le_trans hA.1 hx.1, le_trans hx.2 hB.2⟩
  have hfSub : ContinuousOn f (Set.Icc a b) := hf.mono hSub
  have hStrictSub : StrictMonoOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    exact hStrict (hSub hx) (hSub hy) hxy
  have hLocal := closedIntervalCoordinateInverse_properties hab hfSub hStrictSub
  apply hStrict.injOn (hSub (hLocal.2.1 y hy)) (hGlobal.2.1 y hyGlobal)
  rw [hLocal.2.2.2 y hy, hGlobal.2.2.2 y hyGlobal]

/-- Integral substitution on a subinterval uses the restriction of the one
global inverse. The integrand is required to be continuous only on the old
subinterval. -/
theorem coordinate_globalInverse_subinterval_integral {A B a b : ℝ}
    {f d w : ℝ → ℝ}
    (hAB : A < B) (hA : a ∈ Set.Icc A B) (hB : b ∈ Set.Icc A B)
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc A B))
    (hStrict : StrictMonoOn f (Set.Icc A B))
    (hd : ContinuousOn d (Set.Icc A B))
    (hD : ∀ x ∈ Set.Icc A B, HasDerivWithinAt f (d x) (Set.Icc A B) x)
    (hNonzero : ∀ x ∈ Set.Icc A B, d x ≠ 0)
    (hw : ContinuousOn w (Set.Icc a b)) :
    (∫ y in f a..f b,
      w (closedIntervalCoordinateInverse A B f y) /
        d (closedIntervalCoordinateInverse A B f y)) = ∫ x in a..b, w x := by
  by_cases habEq : a = b
  · subst b
    simp
  have hablt : a < b := lt_of_le_of_ne hab habEq
  have hSub : Set.Icc a b ⊆ Set.Icc A B := by
    intro x hx
    exact ⟨le_trans hA.1 hx.1, le_trans hx.2 hB.2⟩
  have hfSub := hf.mono hSub
  have hStrictSub : StrictMonoOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    exact hStrict (hSub hx) (hSub hy) hxy
  have hdSub := hd.mono hSub
  have hDSub : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt f (d x) (Set.Icc a b) x := by
    intro x hx
    exact (hD x (hSub hx)).mono hSub
  have hNonzeroSub : ∀ x ∈ Set.Icc a b, d x ≠ 0 := by
    intro x hx
    exact hNonzero x (hSub hx)
  have hInvEq : ∀ y ∈ Set.Icc (f a) (f b),
      closedIntervalCoordinateInverse a b f y =
        closedIntervalCoordinateInverse A B f y := by
    intro y hy
    exact closedIntervalCoordinateInverse_eq_global_on_subinterval
      hAB hA hB hablt hf hStrict hy
  have hFab : f a ≤ f b := (hStrict.monotoneOn hA hB) hab
  have hIntEq :
      (∫ y in f a..f b,
        w (closedIntervalCoordinateInverse A B f y) /
          d (closedIntervalCoordinateInverse A B f y)) =
        ∫ y in f a..f b,
          w (closedIntervalCoordinateInverse a b f y) /
            d (closedIntervalCoordinateInverse a b f y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y ∈ Set.Icc (f a) (f b) := by
      simpa only [Set.uIcc_of_le hFab] using hy
    change w (closedIntervalCoordinateInverse A B f y) /
        d (closedIntervalCoordinateInverse A B f y) =
      w (closedIntervalCoordinateInverse a b f y) /
        d (closedIntervalCoordinateInverse a b f y)
    rw [hInvEq y hy']
  exact hIntEq.trans (coordinate_inverse_integral_transport hablt hfSub hStrictSub
    hdSub hDSub hNonzeroSub hw)

/-- Extended-real total variation on a subinterval is unchanged when both
coordinates are expressed through the same certified global inverse. -/
theorem coordinate_globalInverse_subinterval_variation {A B a b : ℝ}
    {f g : ℝ → ℝ} (hAB : A < B)
    (hA : a ∈ Set.Icc A B) (hB : b ∈ Set.Icc A B) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc A B))
    (hStrict : StrictMonoOn f (Set.Icc A B)) :
    eVariationOn (fun y => g (closedIntervalCoordinateInverse A B f y))
        (Set.Icc (f a) (f b)) = eVariationOn g (Set.Icc a b) := by
  by_cases habEq : a = b
  · subst b
    rw [eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl)]
    exact (eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl)).symm
  have hablt : a < b := lt_of_le_of_ne hab habEq
  have hSub : Set.Icc a b ⊆ Set.Icc A B := by
    intro x hx
    exact ⟨le_trans hA.1 hx.1, le_trans hx.2 hB.2⟩
  have hfSub := hf.mono hSub
  have hStrictSub : StrictMonoOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    exact hStrict (hSub hx) (hSub hy) hxy
  have hInvEq : ∀ y ∈ Set.Icc (f a) (f b),
      closedIntervalCoordinateInverse a b f y =
        closedIntervalCoordinateInverse A B f y := by
    intro y hy
    exact closedIntervalCoordinateInverse_eq_global_on_subinterval
      hAB hA hB hablt hf hStrict hy
  calc
    eVariationOn (fun y => g (closedIntervalCoordinateInverse A B f y))
        (Set.Icc (f a) (f b)) =
      eVariationOn (fun y => g (closedIntervalCoordinateInverse a b f y))
        (Set.Icc (f a) (f b)) := by
          apply eVariationOn.congr
          intro y hy
          change g (closedIntervalCoordinateInverse A B f y) =
            g (closedIntervalCoordinateInverse a b f y)
          rw [hInvEq y hy]
    _ = eVariationOn g (Set.Icc a b) :=
      coordinate_inverse_variation_transport hablt hfSub hStrictSub

end ExtensionPrinciple.Proofs
