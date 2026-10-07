import ExtensionPrinciple.Proofs.BlueshiftIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-! P03 terminal-cone blueshift transfer, latest TeX lines 463–475.
Fatou is applied on a compactly truncated open ray; exhaustion follows below.
No terminal-cone bound is a source hypothesis. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

private theorem negative_div_nat_add_two {a : ℝ} (ha : a < 0) (n : ℕ) :
    a < a / ((n : ℝ) + 2) ∧ a / ((n : ℝ) + 2) < 0 := by
  have hn : 0 < (n : ℝ) + 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hn).2
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le (Nat.cast_nonneg n)]
  · exact div_neg_of_neg_of_pos ha hn

private theorem negative_div_nat_add_two_tendsto (a : ℝ) :
    Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
    (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat 2)

theorem original_terminal_blueshift_truncated_bound {ui a B : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBound : Internal.CompleteBlueshiftBound ui F B)
    (ha : a ∈ Set.Ioo ui 0) :
    (∫⁻ u in Set.Ioo ui a, ENNReal.ofReal (blueshiftDensity F u 0)) ≤
      ENNReal.ofReal B := by
  let vn : ℕ → ℝ := fun n => a / ((n : ℝ) + 2)
  let density : ℕ → ℝ → ENNReal :=
    fun n u => ENNReal.ofReal (blueshiftDensity F u (vn n))
  have hv : ∀ n, a < vn n ∧ vn n < 0 := negative_div_nat_add_two ha.2
  have hSeq : Tendsto vn atTop (𝓝 0) := negative_div_nat_add_two_tendsto a
  have hMeas : ∀ n, AEMeasurable (density n) (volume.restrict (Set.Ioo ui a)) := by
    intro n
    have hCont : ContinuousOn (fun u => blueshiftDensity F u (vn n))
        (Set.Ioo ui a) :=
      (source_blueshiftDensity_continuousOn_incomingRay hSource (hv n).2.le).mono
        (fun u hu => ⟨hu.1, lt_trans hu.2 (hv n).1⟩)
    exact (hCont.aemeasurable measurableSet_Ioo).ennreal_ofReal
  have hConverges : ∀ᵐ u ∂volume.restrict (Set.Ioo ui a),
      Tendsto (fun n => density n u) atTop
        (𝓝 (ENNReal.ofReal (blueshiftDensity F u 0))) := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioo] with u hu
    have hp : (u, 0) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, 0)).mpr
        ⟨hu.1.le, lt_trans hu.2 ha.2, le_rfl⟩
    have hJoint := (source_blueshiftDensity_continuousOn_offAxis hSource) (u, 0) hp
    have hPair : Tendsto (fun n => (u, vn n)) atTop (𝓝 (u, 0)) :=
      tendsto_const_nhds.prodMk_nhds hSeq
    have hPairWithin : Tendsto (fun n => (u, vn n)) atTop
        (𝓝[(originalTriangle ui).offAxis] (u, 0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hPair, Filter.Eventually.of_forall ?_⟩
      intro n
      exact (originalTriangle_offAxis_mem_iff ui (u, vn n)).mpr
        ⟨hu.1.le, lt_trans hu.2 (hv n).1, (hv n).2.le⟩
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hJoint.tendsto.comp hPairWithin)
  have hIntegralBound : ∀ n,
      (∫⁻ u in Set.Ioo ui a, density n u) ≤ ENNReal.ofReal B := by
    intro n
    calc
      _ ≤ ∫⁻ u in Set.Ioo ui (vn n), density n u :=
        lintegral_mono_set (fun u hu => ⟨hu.1, lt_trans hu.2 (hv n).1⟩)
      _ ≤ ENNReal.ofReal B := hBound (vn n) ⟨lt_trans ha.1 (hv n).1, (hv n).2⟩
  calc
    _ = ∫⁻ u in Set.Ioo ui a, liminf (fun n => density n u) atTop :=
      lintegral_congr_ae (hConverges.mono (fun u hu => hu.liminf_eq.symm))
    _ ≤ liminf (fun n => ∫⁻ u in Set.Ioo ui a, density n u) atTop :=
      lintegral_liminf_le' hMeas
    _ ≤ ENNReal.ofReal B :=
      liminf_le_of_frequently_le' (Filter.Eventually.of_forall hIntegralBound).frequently

/-- Exhaustion of the terminal ray keeps the origin outside every integration
set and derives the full extended-real bound from the truncated Fatou bounds. -/
theorem original_terminal_blueshift_bound {ui B : ℝ} {F : NullFields}
    (hui : ui < 0)
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBound : Internal.CompleteBlueshiftBound ui F B) :
    (∫⁻ u in Set.Ioo ui 0, ENNReal.ofReal (blueshiftDensity F u 0)) ≤
      ENNReal.ofReal B := by
  let an : ℕ → ℝ := fun n => ui / ((n : ℝ) + 2)
  have hAn : ∀ n, ui < an n ∧ an n < 0 := negative_div_nat_add_two hui
  have hSeq : Tendsto an atTop (𝓝 0) := negative_div_nat_add_two_tendsto ui
  have hMono : Monotone an := by
    intro n m hnm
    have hn : 0 < (n : ℝ) + 2 := by positivity
    have hm : 0 < (m : ℝ) + 2 := by positivity
    have hCast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    dsimp [an]
    apply (div_le_div_iff₀ hn hm).2
    nlinarith [mul_le_mul_of_nonpos_left hCast hui.le]
  have hSets : Monotone (fun n => Set.Ioo ui (an n)) := by
    intro n m hnm u hu
    exact ⟨hu.1, lt_of_lt_of_le hu.2 (hMono hnm)⟩
  have hUnion : (⋃ n, Set.Ioo ui (an n)) = Set.Ioo ui 0 := by
    ext u
    constructor
    · intro hu
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
      exact ⟨hn.1, lt_trans hn.2 (hAn n).2⟩
    · intro hu
      obtain ⟨n, hn⟩ := (hSeq.eventually (Ioi_mem_nhds hu.2)).exists
      exact Set.mem_iUnion.mpr ⟨n, hu.1, hn⟩
  rw [← hUnion, setLIntegral_iUnion_of_directed _ hSets.directed_le]
  apply iSup_le
  intro n
  exact original_terminal_blueshift_truncated_bound hSource hBound (hAn n)

end ExtensionPrinciple.Proofs
