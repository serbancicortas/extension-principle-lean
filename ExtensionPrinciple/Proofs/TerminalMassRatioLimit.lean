import ExtensionPrinciple.Proofs.TerminalAnnulusLower
import ExtensionPrinciple.Proofs.TerminalAnnulusGeometry
import ExtensionPrinciple.Proofs.TerminalConeIntegrability
import ExtensionPrinciple.Proofs.ShrinkingIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Terminal mass/radius decay from the source's annular lower bound and
finite blueshift integral, latest TeX1728–1743. The annulus is selected
from the proved P03 constants; no ratio decay is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Filter Topology

theorem source_terminal_mass_ratio_tendsto_zero {ui B : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hP03 : Internal.GeometryConclusion ui F B) :
    Tendsto (fun u => F.m u 0/F.r u 0) (Internal.endpointFilter ui) (𝓝 0) := by
  obtain ⟨ℓ,Λ,κ,hGeometry⟩ := hP03
  let A := terminalAnnulusFactor ℓ Λ
  let t := fun u => ∫ x in Set.Icc (A*u) u, blueshiftDensity F x 0
    ∂(volume.restrict (Set.Ioo ui 0))
  have hTail : Tendsto t (Internal.endpointFilter ui) (𝓝 0) :=
    integrable_restrict_shrinking_interval_tendsto_zero
      (source_terminal_blueshift_integrable hOriginal ⟨ℓ,Λ,κ,hGeometry⟩)
  have hId : Tendsto (fun u : ℝ => u) (Internal.endpointFilter ui) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hEarlier : Tendsto (fun u : ℝ => A*u) (Internal.endpointFilter ui) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hId
  have hNear : ∀ᶠ u in Internal.endpointFilter ui, ui < A*u :=
    hEarlier.eventually (eventually_gt_nhds hOriginal.1)
  apply tendsto_const_nhds.squeeze' hTail
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : (u,0) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u,0)).mpr ⟨hu.1.le,hu.2,le_rfl⟩
    have hq := (hOriginal.2.1.2.2.1 (u,0) hp.1).2.2.1
    rw [mu_eq_mass_ratio_on hOriginal.2.1 hp.1] at hq
    have : 0 ≤ 2*(F.m u 0/F.r u 0) := by simpa only [mul_div_assoc] using hq
    linarith
  · filter_upwards [self_mem_nhdsWithin,hNear] with u hu ha
    obtain ⟨hau,hDouble⟩ := geometry_terminal_annulus_radius_double
      hGeometry.1 ⟨hu.1.le,hu.2⟩ ha.le
    have hSubset : Set.Icc (A*u) u ⊆ Set.Ioo ui 0 := by
      intro x hx
      exact ⟨ha.trans_le hx.1,hx.2.trans_lt hu.2⟩
    have hBound := source_terminal_annular_integral_lower hOriginal ha.le hau.le hu.2 hDouble
    have hEqual : t u = ∫ x in A*u..u, blueshiftDensity F x 0 := by
      dsimp [t]
      rw [Measure.restrict_restrict_of_subset hSubset,
        integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hau.le]
    rw [hEqual]
    exact hBound

end ExtensionPrinciple.Proofs
