import ExtensionPrinciple.Proofs.BasicCalculus

/-! Elementary bounded exponential comparison used at latest TeX 624–630.
No smallness premise is required. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The exponential is Lipschitz between two points with bounded exponentials. -/
theorem abs_exp_sub_le_of_endpoint_bounds {a b L : ℝ}
    (ha : Real.exp a ≤ L) (hb : Real.exp b ≤ L) :
    |Real.exp a - Real.exp b| ≤ L * |a - b| := by
  let I := Set.Icc (min a b) (max a b)
  have hDerivative : ∀ z ∈ I, HasDerivWithinAt Real.exp (Real.exp z) I z :=
    fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt
  have hBound : ∀ z ∈ I, ‖Real.exp z‖ ≤ L := by
    intro z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    rcases le_total a b with hab | hba
    · exact (Real.exp_le_exp.mpr (by simpa only [max_eq_right hab] using hz.2)).trans hb
    · exact (Real.exp_le_exp.mpr (by simpa only [max_eq_left hba] using hz.2)).trans ha
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDerivative hBound
    (convex_Icc (min a b) (max a b)) (x := b) (y := a)
    ⟨min_le_right a b, le_max_right a b⟩ ⟨min_le_left a b, le_max_left a b⟩
  simpa only [Real.norm_eq_abs] using h

end ExtensionPrinciple.Proofs
