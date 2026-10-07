import ExtensionPrinciple.Proofs.GeometryRayCalculus
import ExtensionPrinciple.Internal.Geometry

/-! P04 selected-ray calculus, latest TeX 555–565. The terminal integral
certificate is supplied by proved P03, not an additional root hypothesis. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem terminal_blueshift_integrable_and_bound {ui B : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) (hB : 0 ≤ B)
    (hTerminal : Internal.LimitingConeBlueshiftBound ui F B) :
    Integrable (fun u => blueshiftDensity F u 0) (volume.restrict (Set.Ioo ui 0)) ∧
      (∫ u in Set.Ioo ui 0, blueshiftDensity F u 0) ≤ B := by
  let I := Set.Ioo ui 0
  let f : ℝ → ℝ := fun u => blueshiftDensity F u 0
  have hContinuous : ContinuousOn f I :=
    source_blueshiftDensity_continuousOn_incomingRay hSource le_rfl
  have hMeasurable : AEStronglyMeasurable f (volume.restrict I) :=
    hContinuous.aestronglyMeasurable measurableSet_Ioo
  have hNonneg : 0 ≤ᵐ[volume.restrict I] f := by
    filter_upwards [self_mem_ae_restrict (μ := volume) (s := I) measurableSet_Ioo]
      with u hu
    exact source_blueshiftDensity_nonneg_on_offAxis hSource
      ((originalTriangle_offAxis_mem_iff ui (u, 0)).mpr ⟨hu.1.le, hu.2, le_rfl⟩)
  have hExtendedBound : (∫⁻ u in I, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal B := hTerminal
  have hFinite : (∫⁻ u in I, ENNReal.ofReal (f u)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hExtendedBound
  have hIntegrable : Integrable f (volume.restrict I) :=
    (lintegral_ofReal_ne_top_iff_integrable hMeasurable hNonneg).mp hFinite
  have hOfRealBound : ENNReal.ofReal (∫ u in I, f u) ≤ ENNReal.ofReal B := by
    rw [ofReal_integral_eq_lintegral_ofReal hIntegrable hNonneg]
    exact hExtendedBound
  exact ⟨hIntegrable, (ENNReal.ofReal_le_ofReal_iff hB).mp hOfRealBound⟩

/-- The same finite selected-ray bound includes the regular terminal cone. -/
theorem selectedRay_blueshift_subsegment_integral_bound {ui u v B : ℝ}
    {F : NullFields} (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hTerminal : Internal.LimitingConeBlueshiftBound ui F B)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    0 ≤ ∫ s in ui..u, blueshiftDensity F s v ∧
      (∫ s in ui..u, blueshiftDensity F s v) ≤ B := by
  by_cases hv : v < 0
  · exact source_blueshift_subsegment_integral_bound hSource hBlueshift hB hui huv hv
  have hvEq : v = 0 := le_antisymm hv0 (not_lt.mp hv)
  subst v
  have hRay := terminal_blueshift_integrable_and_bound hSource hB hTerminal
  have hNonnegSegment : ∀ s ∈ Set.Icc ui u, 0 ≤ blueshiftDensity F s 0 := by
    intro s hs
    exact source_blueshiftDensity_nonneg_on_offAxis hSource
      ((originalTriangle_offAxis_mem_iff ui (s, 0)).mpr
        ⟨hs.1, lt_of_le_of_lt hs.2 huv, le_rfl⟩)
  have hNonneg : 0 ≤ ∫ s in ui..u, blueshiftDensity F s 0 :=
    intervalIntegral.integral_nonneg hui hNonnegSegment
  have hNonnegOpen : 0 ≤ᵐ[volume.restrict (Set.Ioo ui 0)]
      (fun s => blueshiftDensity F s 0) := by
    filter_upwards [self_mem_ae_restrict (μ := volume) (s := Set.Ioo ui 0)
      measurableSet_Ioo] with s hs
    exact source_blueshiftDensity_nonneg_on_offAxis hSource
      ((originalTriangle_offAxis_mem_iff ui (s, 0)).mpr ⟨hs.1.le, hs.2, le_rfl⟩)
  have hSub : Set.Ioc ui u ⊆ Set.Ioo ui 0 := by
    intro s hs
    exact ⟨hs.1, lt_of_le_of_lt hs.2 huv⟩
  have hSubIntegral : (∫ s in Set.Ioc ui u, blueshiftDensity F s 0) ≤
      ∫ s in Set.Ioo ui 0, blueshiftDensity F s 0 := by
    apply setIntegral_mono_set hRay.1 hNonnegOpen
    exact ae_of_all _ hSub
  refine ⟨hNonneg, ?_⟩
  rw [intervalIntegral.integral_of_le hui]
  exact hSubIntegral.trans hRay.2

end ExtensionPrinciple.Proofs
