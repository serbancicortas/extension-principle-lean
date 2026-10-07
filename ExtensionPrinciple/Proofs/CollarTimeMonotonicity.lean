import ExtensionPrinciple.Proofs.CollarTimePrimitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Strict monotonicity of the model-time primitive needed to derive actual
arrival from the duration budget in latest TeX 961–967,1000–1004. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The collar time primitive increases strictly above the mass-budget gap. -/
theorem collarTimePrimitive_strictMonoOn {M b L : ℝ}
    (hM : 0 ≤ M) (hGap : 2*M < b) :
    StrictMonoOn (fun r => r+2*M*Real.log (r-2*M)) (Set.Icc b L) := by
  have hPoint : ∀ r ∈ Set.Icc b L, 2*M < r :=
    fun r hr => hGap.trans_le hr.1
  have hC : ContinuousOn (fun r => r+2*M*Real.log (r-2*M)) (Set.Icc b L) :=
    continuousOn_id.add (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).log
        (fun r hr => ne_of_gt (sub_pos.mpr (hPoint r hr)))))
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc b L) hC
  · intro r hr
    exact (collarTimePrimitive_hasDerivAt (hPoint r (interior_subset hr))).hasDerivWithinAt
  · intro r hr
    have hGapR := hPoint r (interior_subset hr)
    have hR : 0 < r := by nlinarith only [hM,hGapR]
    exact div_pos hR (sub_pos.mpr hGapR)

end ExtensionPrinciple.Proofs
