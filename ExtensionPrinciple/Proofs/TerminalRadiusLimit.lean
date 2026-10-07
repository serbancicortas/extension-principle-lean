import ExtensionPrinciple.Internal.TerminalCone
import Mathlib.Topology.Order.Basic

/-! P18 radius limit from the internally proved P03 geometry, latest TeX1725–1727.
The punctured endpoint filter is retained; no endpoint field value is used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem geometry_terminal_radius_tendsto_zero {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ) :
    Tendsto (fun u => F.r u 0) (Internal.endpointFilter ui) (𝓝 0) := by
  have hId : Tendsto (fun u : ℝ => u) (Internal.endpointFilter ui) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hUpper : Tendsto (fun u : ℝ => Λ * (-u)) (Internal.endpointFilter ui) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hId.neg
  apply tendsto_const_nhds.squeeze' hUpper
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hBounds := hGeometry.2.2.2.2 u ⟨hu.1.le,hu.2⟩
    exact (mul_nonneg hGeometry.1.le (neg_nonneg.mpr hu.2.le)).trans hBounds.1
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hGeometry.2.2.2.2 u ⟨hu.1.le,hu.2⟩).2

end ExtensionPrinciple.Proofs
