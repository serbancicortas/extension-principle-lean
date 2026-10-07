import ExtensionPrinciple.Internal.BasicCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Basic

/-! Absolute continuity of the finite integral used in the terminal-cone
annular contradiction, latest TeX1727–1741. The actual source integrability
is produced separately, rather than imposed on the frozen theorem. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Filter Topology

theorem integrable_restrict_shrinking_interval_tendsto_zero
    {ui A : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Set.Ioo ui 0))) :
    Tendsto (fun u => ∫ x in Set.Icc (A*u) u, f x
      ∂(volume.restrict (Set.Ioo ui 0))) (Internal.endpointFilter ui) (𝓝 0) := by
  have hId : Tendsto (fun u : ℝ => u) (Internal.endpointFilter ui) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hLength : Tendsto (fun u : ℝ => u-A*u) (Internal.endpointFilter ui) (𝓝 0) := by
    simpa using hId.sub (tendsto_const_nhds.mul hId)
  have hVolume : Tendsto (fun u : ℝ => volume (Set.Icc (A*u) u))
      (Internal.endpointFilter ui) (𝓝 0) := by
    simpa only [Real.volume_Icc, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLength
  apply hf.tendsto_setIntegral_nhds_zero
  exact tendsto_const_nhds.squeeze' hVolume
    (Eventually.of_forall (fun _ => bot_le))
    (Eventually.of_forall (fun u => Measure.restrict_apply_le _ _))

end ExtensionPrinciple.Proofs
