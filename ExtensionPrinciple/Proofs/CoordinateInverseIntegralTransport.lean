import ExtensionPrinciple.Proofs.CoordinateIntegralTransport
import ExtensionPrinciple.Proofs.ClosedCoordinateInverse

/-! Density transport through the concrete coordinate inverse,
sourceTeX801–850. Generic calculus premises are for internal discharge. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- An old-label density divided by coordinate speed integrates to the same
value in the new coordinate on the exact corresponding closed interval. -/
theorem coordinate_inverse_integral_transport {a b : ℝ} {f d w : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b)) (hd : ContinuousOn d (Set.Icc a b))
    (hD : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (hNonzero : ∀ x ∈ Set.Icc a b, d x ≠ 0)
    (hw : ContinuousOn w (Set.Icc a b)) :
    (∫ y in f a..f b, w (closedIntervalCoordinateInverse a b f y) /
      d (closedIntervalCoordinateInverse a b f y)) = ∫ x in a..b, w x := by
  let inv := closedIntervalCoordinateInverse a b f
  let g := fun y => w (inv y) / d (inv y)
  have hData := closedIntervalCoordinateInverse_properties hab hf hStrict
  have hInvC := closedIntervalCoordinateInverse_continuousOn hab hf hStrict
  have hgImage : ContinuousOn g (f '' Set.Icc a b) := by
    rw [hData.1]
    exact (hw.comp hInvC hData.2.1).div (hd.comp hInvC hData.2.1)
      (fun y hy => hNonzero _ (hData.2.1 y hy))
  have hSub := coordinate_integral_transport hab hf hd hD hgImage
  have hEq : (∫ x in a..b, g (f x) * d x) = ∫ x in a..b, w x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab.le] using hx
    dsimp [g,inv]
    rw [hData.2.2.1 x hx',div_mul_cancel₀ _ (hNonzero x hx')]
  exact hSub.symm.trans hEq

end ExtensionPrinciple.Proofs
