import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Model-time primitive in the collar lemma, latest TeX961–967,1000–1004.
Its parameters and positive denominator are local source collar conditions;
the actual ray and differential comparison remain separate internal proofs. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The primitive of 1/(1-2M/r) used for the exact arrival budget. -/
theorem collarTimePrimitive_hasDerivAt {M r : ℝ} (hGap : 2*M < r) :
    HasDerivAt (fun x : ℝ => x+2*M*Real.log (x-2*M))
      (r/(r-2*M)) r := by
  have hDen := ne_of_gt (sub_pos.mpr hGap)
  have hLog := ((hasDerivAt_id r).sub_const (2*M)).log hDen
  have hDerivative := (hasDerivAt_id r).add (hLog.const_mul (2*M))
  apply hDerivative.congr_deriv
  dsimp only [id]
  field_simp [hDen]
  ring

/-- The primitive's difference is exactly the displayed source time budget. -/
theorem collarTimePrimitive_difference {M b L : ℝ}
    (hGap : 2*M < b) (hbL : b ≤ L) :
    (L+2*M*Real.log (L-2*M))-(b+2*M*Real.log (b-2*M)) =
      (L-b)+2*M*Real.log ((L-2*M)/(b-2*M)) := by
  have hb : b-2*M ≠ 0 := ne_of_gt (sub_pos.mpr hGap)
  have hL : L-2*M ≠ 0 := ne_of_gt (sub_pos.mpr (hGap.trans_le hbL))
  rw [Real.log_div hL hb]
  ring

end ExtensionPrinciple.Proofs
