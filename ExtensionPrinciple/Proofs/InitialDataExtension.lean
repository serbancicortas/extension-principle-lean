import ExtensionPrinciple.Proofs.TranslationCalculus
import ExtensionPrinciple.Internal.BasicCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compactly localized C¹ extension and its application to the translated
initial alpha datum. Source: latest TeX lines 1931–1945. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set Topology

/-- Extend a C¹ function from an open neighborhood of a compact set to the
whole real line, preserving its values on that compact set. The cutoff is
constructed with support whose closure lies in the given open set. -/
theorem exists_contDiff_extension_of_compact_subset_open
    {K O : Set ℝ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (a : ℝ → ℝ) (ha : ContDiffOn ℝ 1 a O) :
    ∃ (g : ℝ → ℝ) (W : Set ℝ), ContDiff ℝ 1 g ∧ IsOpen W ∧
      K ⊆ W ∧ W ⊆ O ∧ ∀ x ∈ W, g x = a x := by
  classical
  obtain ⟨V, hVopen, hKV, hVclosure⟩ :=
    hK.exists_isOpen_closure_subset (hO.mem_nhdsSet.mpr hKO)
  have hVmem : V ∈ 𝓝ˢ K := hVopen.mem_nhdsSet.mpr hKV
  obtain ⟨W, hWopen, hKW, hWclosure⟩ :=
    hK.exists_isOpen_closure_subset hVmem
  obtain ⟨χ, hχC1, _, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff hVopen isClosed_closure hWclosure
  let g : ℝ → ℝ := fun x => if x ∈ O then χ x * a x else 0
  have hgO : ContDiffOn ℝ 1 g O := by
    apply (hχC1.contDiffOn.mul ha).congr
    intro x hx
    simp [g, hx]
  have hχzero : ∀ x ∈ (closure V)ᶜ, χ x = 0 := by
    intro x hx
    have hnot : x ∉ Function.support χ := by
      rw [hχsupport]
      exact fun hs => hx (subset_closure hs)
    simpa [Function.mem_support] using hnot
  have hgt : ContDiffOn ℝ 1 g (closure V)ᶜ := by
    apply (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) _).congr
    intro x hx
    by_cases hxO : x ∈ O
    · simp [g, hxO, hχzero x hx]
    · simp [g, hxO]
  have hCover : O ∪ (closure V)ᶜ = Set.univ := by
    ext x
    by_cases hx : x ∈ O
    · simp [hx]
    · have hnotClosure : x ∉ closure V := fun hxc => hx (hVclosure hxc)
      simp [hx, hnotClosure]
  have hGlobal : ContDiff ℝ 1 g :=
    contDiff_of_contDiffOn_union_of_isOpen hgO hgt hCover hO isClosed_closure.isOpen_compl
  have hWtoO : W ⊆ O := by
    intro x hx
    exact hVclosure (subset_closure (hWclosure (subset_closure hx)))
  refine ⟨g, W, hGlobal, hWopen, hKW, hWtoO, ?_⟩
  intro x hx
  have hxV : x ∈ V := hWclosure (subset_closure hx)
  have hχx : χ x = 1 := (hχone x).mp (subset_closure hx)
  simp [g, hWtoO hx, hχx]

/-- The translated initial alpha trace admits a C¹ extension to the half-line,
with equality on the full normalized initial interval. -/
theorem translated_initial_alpha_has_C1_datum
    {ui : ℝ} {F : NullFields} (hui : ui < 0)
    (hDatum : C1InitialAlphaOnNeighborhood ui F) :
    ∃ a0 : ℝ → ℝ, C1DatumOnHalfLine a0 ∧
      ∀ V ∈ Set.Icc 0 (-ui),
        a0 V = alpha (translatedFields ui F) 0 V := by
  rcases hDatum with ⟨O, a, hO, hIntervalO, hC1, hMatch⟩
  let O' : Set ℝ := (fun V : ℝ => V + ui) ⁻¹' O
  let a' : ℝ → ℝ := fun V => a (V + ui)
  have hVstar : 0 < -ui := neg_pos.mpr hui
  have hO' : IsOpen O' := hO.preimage (continuous_id.add continuous_const)
  have hInterval : Set.Icc 0 (-ui) ⊆ O' := by
    intro V hV
    change V + ui ∈ O
    apply hIntervalO
    constructor <;> linarith [hV.1, hV.2]
  have ha'C1 : ContDiffOn ℝ 1 a' O' := by
    apply hC1.comp (contDiff_id.add contDiff_const).contDiffOn
    intro V hV
    exact hV
  obtain ⟨g, W, hgC1, hWopen, hIntervalW, hWO, hgMatch⟩ :=
    exists_contDiff_extension_of_compact_subset_open isCompact_Icc hO' hInterval a' ha'C1
  refine ⟨g, (contDiffOn_univ.mpr hgC1).mono (subset_univ _), ?_⟩
  intro V hV
  have htranslated : g V = a (V + ui) := hgMatch V (hIntervalW hV)
  rw [htranslated, alpha_translatedFields, zero_add]
  exact (hMatch (V + ui) (by constructor <;> linarith [hV.1, hV.2])).symm

end ExtensionPrinciple.Proofs
