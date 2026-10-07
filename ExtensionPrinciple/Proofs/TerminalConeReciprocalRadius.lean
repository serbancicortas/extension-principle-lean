import ExtensionPrinciple.Internal.TerminalCone
import ExtensionPrinciple.Proofs.BasicCalculus
import ExtensionPrinciple.Proofs.SidewaysRadiusIntegral

/-! Reciprocal-radius integration on the terminal incoming ray.
Source correspondence: bounded-blueshift-extension.tex, lines 1728–1741.
This is an ordinary source-derived calculus identity on compact subsegments;
it makes no terminal-limit assertion. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

/-- Integrate the reciprocal-radius derivative on a compact subsegment of the
regular terminal ray. Positivity, continuity, and the primitive radius law
are all consequences of the original source assumptions. -/
theorem source_terminal_reciprocal_radius_integral
    {ui a b : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hui : ui ≤ a) (hab : a ≤ b) (hb0 : b < 0) :
    (∫ u in a..b, (-F.nu u 0) / (F.r u 0) ^ 2) =
      (F.r b 0)⁻¹ - (F.r a 0)⁻¹ := by
  let hSource : Internal.SourceSolution (originalTriangle ui) F := hOriginal.2.1
  have hRadiusContinuous : ContinuousOn (fun u => F.r u 0) (Set.Icc a b) :=
    source_radius_continuousOn_uSegment hSource hui hb0 hb0.le le_rfl
  have hNuContinuous : ContinuousOn (fun u => F.nu u 0) (Set.Icc a b) :=
    source_nu_continuousOn_uSegment hSource hui hb0 hb0.le le_rfl
  have hRadiusPositive : ∀ u ∈ Set.Icc a b, 0 < F.r u 0 := by
    intro u hu
    have hu0 : u < 0 := lt_of_le_of_lt hu.2 hb0
    have hp : (u, 0) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, 0)).mpr
        ⟨hui.trans hu.1, hu0, le_rfl⟩
    exact hSource.2.1.2.2.2.2 (u, 0) hp
  have hRadiusDerivative : ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun u => F.r u 0) (F.nu u 0) u := by
    intro u hu
    have hu0 : u < 0 := hu.2.trans hb0
    have hp : (u, 0) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, 0)).mpr
        ⟨hui.trans hu.1.le, hu0, le_rfl⟩
    rcases hSource.2.2.2 with ⟨hRadiusU, _, _, _, _, _, _, _, _, _⟩
    have hWithin := hRadiusU (u, 0) hp.1
    have hSliceNhds : (originalTriangle ui).uSlice 0 ∈ 𝓝 u := by
      apply Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2)
      intro x hx
      have hx0 : x < 0 := lt_trans hx.2 hb0
      exact (originalTriangle_uSlice_mem_iff ui 0 x le_rfl).mpr
        ⟨hui.trans hx.1.le, hx0.le, hx0⟩
    exact hWithin.hasDerivAt hSliceNhds
  have hRadiusIntegral :=
    intervalIntegral_div_radius_sq_of_hasDerivAt hab
      hRadiusContinuous hNuContinuous hRadiusPositive hRadiusDerivative
  calc
    (∫ u in a..b, (-F.nu u 0) / (F.r u 0) ^ 2) =
        ∫ u in a..b, -(F.nu u 0 / (F.r u 0) ^ 2) := by
          congr 1
          funext u
          ring
    _ = -∫ u in a..b, F.nu u 0 / (F.r u 0) ^ 2 :=
      intervalIntegral.integral_neg
    _ = (F.r b 0)⁻¹ - (F.r a 0)⁻¹ := by
      rw [hRadiusIntegral]
      ring

end ExtensionPrinciple.Proofs
