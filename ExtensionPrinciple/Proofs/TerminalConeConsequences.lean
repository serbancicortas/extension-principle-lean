import ExtensionPrinciple.Proofs.TerminalMassRatioLimit

/-! The two source consequences of terminal m/r decay, latest TeX1742–1743.
The decay premise here is the explicit proved predecessor conclusion,
consumed internally by the exact frozen P18 closure. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_terminal_linear_mass_tendsto_zero {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hRatio : Tendsto (fun u => F.m u 0/F.r u 0) (Internal.endpointFilter ui) (𝓝 0)) :
    Tendsto (fun u => F.m u 0/(-u)) (Internal.endpointFilter ui) (𝓝 0) := by
  have hUpper : Tendsto (fun u => Λ*(F.m u 0/F.r u 0))
      (Internal.endpointFilter ui) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hRatio
  apply tendsto_const_nhds.squeeze' hUpper
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : (u,0) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u,0)).mpr ⟨hu.1.le,hu.2,le_rfl⟩
    have hr := hOriginal.2.1.2.1.2.2.2.2 (u,0) hp
    have hq := (hOriginal.2.1.2.2.1 (u,0) hp.1).2.2.1
    rw [mu_eq_mass_ratio_on hOriginal.2.1 hp.1] at hq
    have hNum := (le_div_iff₀ hr).mp hq
    have hM : 0 ≤ F.m u 0 := by nlinarith
    exact div_nonneg hM (neg_nonneg.mpr hu.2.le)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : (u,0) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u,0)).mpr ⟨hu.1.le,hu.2,le_rfl⟩
    have hr := hOriginal.2.1.2.1.2.2.2.2 (u,0) hp
    have hq := (hOriginal.2.1.2.2.1 (u,0) hp.1).2.2.1
    rw [mu_eq_mass_ratio_on hOriginal.2.1 hp.1] at hq
    have hNum := (le_div_iff₀ hr).mp hq
    have hM : 0 ≤ F.m u 0 := by nlinarith
    have hRupper := (hGeometry.2.2.2.2 u ⟨hu.1.le,hu.2⟩).2
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (neg_pos.mpr hu.2) hr).2
    have hScaled := mul_le_mul_of_nonneg_left hRupper hM
    nlinarith only [hScaled]

theorem source_terminal_mu_tendsto_zero {ui : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hRatio : Tendsto (fun u => F.m u 0/F.r u 0) (Internal.endpointFilter ui) (𝓝 0)) :
    Tendsto (fun u => mu F u 0) (Internal.endpointFilter ui) (𝓝 0) := by
  have hScaled : Tendsto (fun u => 2*(F.m u 0/F.r u 0))
      (Internal.endpointFilter ui) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hRatio
  apply hScaled.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : (u,0) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (u,0)).mpr ⟨hu.1.le,hu.2.le,hu.2,le_rfl⟩
  simpa only [mul_div_assoc] using (mu_eq_mass_ratio_on hOriginal.2.1 hp).symm

end ExtensionPrinciple.Proofs
