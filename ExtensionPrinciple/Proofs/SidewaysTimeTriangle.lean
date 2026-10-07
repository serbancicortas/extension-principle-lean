import ExtensionPrinciple.StatementInterface
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-! A concrete compact time triangle and a canonical continuous extension.
Source correspondence: latest TeX 1119–1138. The stopped-ray geometry and
the later Volterra operator estimates are not part of this file. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The time triangle `0 ≤ t ≤ s ≤ T`, in `(s,t)` coordinates. -/
def sidewaysTimeTriangle (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}

/-- First coordinate of the canonical retraction to the time triangle. -/
def sidewaysTimeTriangleClampS (T : ℝ) (p : ℝ × ℝ) : ℝ :=
  min T (max 0 p.1)

/-- Second coordinate of the canonical retraction to the time triangle. -/
def sidewaysTimeTriangleClampT (T : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (sidewaysTimeTriangleClampS T p) (max 0 p.2)

/-- Clamp both coordinates and enforce `t ≤ s`. -/
def sidewaysTimeTriangleRetraction (T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (sidewaysTimeTriangleClampS T p, sidewaysTimeTriangleClampT T p)

/-- Extend a function from the time triangle by composing with its canonical
retraction. -/
def sidewaysTimeTriangleExtension (T : ℝ) (f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  f (sidewaysTimeTriangleRetraction T p)

private theorem sidewaysTimeTriangle_retraction_continuous {T : ℝ} :
    Continuous (sidewaysTimeTriangleRetraction T) := by
  have hs : Continuous (sidewaysTimeTriangleClampS T) :=
    continuous_const.min (continuous_const.max continuous_fst)
  have ht : Continuous (sidewaysTimeTriangleClampT T) :=
    hs.min (continuous_const.max continuous_snd)
  exact hs.prodMk ht

private theorem sidewaysTimeTriangle_retraction_maps {T : ℝ}
    (hT : 0 ≤ T) (p : ℝ × ℝ) :
    sidewaysTimeTriangleRetraction T p ∈ sidewaysTimeTriangle T := by
  have hs0 : 0 ≤ sidewaysTimeTriangleClampS T p :=
    le_min hT (le_max_left 0 p.1)
  have ht0 : 0 ≤ sidewaysTimeTriangleClampT T p :=
    le_min hs0 (le_max_left 0 p.2)
  exact ⟨ht0, min_le_left _ _, min_le_left _ _⟩

private theorem sidewaysTimeTriangle_retraction_eq_self {T : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ sidewaysTimeTriangle T) :
    sidewaysTimeTriangleRetraction T p = p := by
  rcases hp with ⟨h0t, hts, hsT⟩
  apply Prod.ext
  · dsimp [sidewaysTimeTriangleRetraction, sidewaysTimeTriangleClampS]
    rw [max_eq_right (h0t.trans hts), min_eq_right hsT]
  · dsimp [sidewaysTimeTriangleRetraction, sidewaysTimeTriangleClampT,
      sidewaysTimeTriangleClampS]
    rw [max_eq_right h0t, max_eq_right (h0t.trans hts),
      min_eq_right hsT, min_eq_right hts]

/-- The retraction is continuous, maps every point into the triangle, and fixes
the triangle pointwise. -/
theorem sidewaysTimeTriangle_retraction_properties {T : ℝ} (hT : 0 ≤ T) :
    Continuous (sidewaysTimeTriangleRetraction T) ∧
      (∀ p, sidewaysTimeTriangleRetraction T p ∈ sidewaysTimeTriangle T) ∧
      (∀ p ∈ sidewaysTimeTriangle T,
        sidewaysTimeTriangleRetraction T p = p) := by
  exact ⟨sidewaysTimeTriangle_retraction_continuous,
    sidewaysTimeTriangle_retraction_maps hT,
    fun p hp => sidewaysTimeTriangle_retraction_eq_self hp⟩

private theorem sidewaysTimeTriangle_isClosed (T : ℝ) :
    IsClosed (sidewaysTimeTriangle T) := by
  have hLow : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} :=
    isClosed_Ici.preimage continuous_snd
  have hOrder : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} :=
    isClosed_le continuous_snd continuous_fst
  have hHigh : IsClosed {p : ℝ × ℝ | p.1 ≤ T} :=
    isClosed_Iic.preimage continuous_fst
  have hEq : sidewaysTimeTriangle T =
      {p : ℝ × ℝ | 0 ≤ p.2} ∩
        ({p | p.2 ≤ p.1} ∩ {p | p.1 ≤ T}) := by
    ext p
    simp [sidewaysTimeTriangle]
  rw [hEq]
  exact hLow.inter (hOrder.inter hHigh)

/-- The closed time triangle is compact for every nonnegative terminal time. -/
theorem sidewaysTimeTriangle_isCompact {T : ℝ} (_hT : 0 ≤ T) :
    IsCompact (sidewaysTimeTriangle T) := by
  have hBox : IsCompact (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    isCompact_Icc.prod isCompact_Icc
  have hSubset : sidewaysTimeTriangle T ⊆ Set.Icc 0 T ×ˢ Set.Icc 0 T := by
    intro p hp
    rcases hp with ⟨h0t, hts, hsT⟩
    exact ⟨⟨h0t.trans hts, hsT⟩,
      ⟨h0t, hts.trans hsT⟩⟩
  exact IsCompact.of_isClosed_subset hBox (sidewaysTimeTriangle_isClosed T)
    hSubset

/-- Any continuous function on the triangle has a globally continuous
extension supplied by the concrete retraction, with the original values on
the whole triangle. -/
theorem sidewaysTimeTriangle_extension_properties {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (sidewaysTimeTriangle T)) :
    Continuous (sidewaysTimeTriangleExtension T f) ∧
      (∀ p ∈ sidewaysTimeTriangle T,
        sidewaysTimeTriangleExtension T f p = f p) := by
  have hRetContinuous := sidewaysTimeTriangle_retraction_continuous (T := T)
  have hRetMaps := sidewaysTimeTriangle_retraction_maps hT
  have hExtensionContinuous :
      Continuous (sidewaysTimeTriangleExtension T f) := by
    change Continuous (f ∘ sidewaysTimeTriangleRetraction T)
    exact hf.comp_continuous hRetContinuous hRetMaps
  refine ⟨hExtensionContinuous, ?_⟩
  intro p hp
  change f (sidewaysTimeTriangleRetraction T p) = f p
  rw [sidewaysTimeTriangle_retraction_eq_self hp]

end ExtensionPrinciple.Proofs
