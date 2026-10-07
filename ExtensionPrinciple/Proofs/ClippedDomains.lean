import ExtensionPrinciple.Proofs.JointCalculus
import ExtensionPrinciple.Proofs.DomainCalculus

/-! Compact clipped triangles and their strict interior. Source geometry is
the fixed original triangle from TeX lines 58–117 and local compact domains
from lines 332–355; this module states no derivative extension. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

def clippedTriangle (ui b : ℝ) : Set Point :=
  {p | ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0 ∧ p.1 ≤ b}

def strictClippedTriangle (ui b : ℝ) : Set Point :=
  strictTriangleInterior ui ∩ {p | p.1 < b}

private theorem clippedTriangle_eq_closedTriangle_inter (ui b : ℝ) :
    clippedTriangle ui b =
      (closedTriangle ui 0).points ∩ {p : Point | p.1 ≤ b} := by
  ext p
  change (ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 0 ∧ p.1 ≤ b) ↔
    ((ui ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ 0 ∧ p.2 ≤ 0) ∧ p.1 ≤ b)
  constructor
  · rintro ⟨hui, huv, hv0, hub⟩
    exact ⟨⟨hui, huv, le_trans huv hv0, hv0⟩, hub⟩
  · rintro ⟨⟨hui, huv, _, hv0⟩, hub⟩
    exact ⟨hui, huv, hv0, hub⟩

theorem clippedTriangle_isCompact (ui b : ℝ) :
    IsCompact (clippedTriangle ui b) := by
  rw [clippedTriangle_eq_closedTriangle_inter]
  exact (closedTriangle_points_compact ui 0).inter_right
    (isClosed_le continuous_fst continuous_const)

theorem clippedTriangle_subset_originalTriangle {ui b : ℝ} (hb0 : b < 0) :
    clippedTriangle ui b ⊆ (originalTriangle ui).points := by
  intro p hp
  rcases hp with ⟨hui, huv, hv0, hub⟩
  exact (originalTriangle_mem_iff ui p).mpr
    ⟨hui, huv, lt_of_le_of_lt hub hb0, hv0⟩

theorem strictClippedTriangle_isOpen (ui b : ℝ) :
    IsOpen (strictClippedTriangle ui b) := by
  unfold strictClippedTriangle
  exact (strictTriangleInterior_isOpen ui).inter
    (isOpen_lt continuous_fst continuous_const)

theorem strictClippedTriangle_subset_strictTriangleInterior (ui b : ℝ) :
    strictClippedTriangle ui b ⊆ strictTriangleInterior ui :=
  Set.inter_subset_left

private theorem weighted_order {a d xl xr yl yr : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hxl : xl < xr) (hyl : yl ≤ yr) :
    a * xl + d * yl < a * xr + d * yr := by
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left hxl ha) (mul_le_mul_of_nonneg_left hyl hd)

theorem strictClippedTriangle_isConvex (ui b : ℝ) :
    Convex ℝ (strictClippedTriangle ui b) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy c d hc hd hcd
  rcases hx with ⟨⟨hxu, hxuv, hxv0⟩, hxub⟩
  rcases hy with ⟨⟨hyu, hyv, hyv0⟩, hyub⟩
  have hfst : (c • x + d • y).1 = c * x.1 + d * y.1 := by simp [smul_eq_mul]
  have hsnd : (c • x + d • y).2 = c * x.2 + d * y.2 := by simp [smul_eq_mul]
  have weighted_gt {k x y : ℝ} (hx : k < x) (hy : k ≤ y) :
      k < c * x + d * y := by
    have hcx := mul_lt_mul_of_pos_left hx hc
    have hdy := mul_le_mul_of_nonneg_left hy (le_of_lt hd)
    have hbase : c * k + d * k = k := by rw [← add_mul, hcd, one_mul]
    rw [← hbase]
    exact add_lt_add_of_lt_of_le hcx hdy
  have weighted_lt {k x y : ℝ} (hx : x < k) (hy : y ≤ k) :
      c * x + d * y < k := by
    have hcx := mul_lt_mul_of_pos_left hx hc
    have hdy := mul_le_mul_of_nonneg_left hy (le_of_lt hd)
    have hbase : c * k + d * k = k := by rw [← add_mul, hcd, one_mul]
    rw [← hbase]
    exact add_lt_add_of_lt_of_le hcx hdy
  change ((ui < (c • x + d • y).1 ∧
      (c • x + d • y).1 < (c • x + d • y).2 ∧
      (c • x + d • y).2 < 0) ∧ (c • x + d • y).1 < b)
  rw [hfst, hsnd]
  exact ⟨⟨weighted_gt hxu hyu.le,
    weighted_order hc (le_of_lt hd) hxuv hyv.le,
    weighted_lt hxv0 hyv0.le⟩,
    weighted_lt hxub hyub.le⟩

private theorem weighted_strictLower {a d x y k : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (had : a + d = 1)
    (hx : k < x) (hy : k ≤ y) : k < a * x + d * y := by
  have hax := mul_lt_mul_of_pos_left hx ha
  have hdy := mul_le_mul_of_nonneg_left hy hd
  have hbase : a * k + d * k = k := by rw [← add_mul, had, one_mul]
  rw [← hbase]
  exact add_lt_add_of_lt_of_le hax hdy

private theorem weighted_strictUpper {a d x y k : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (had : a + d = 1)
    (hx : x < k) (hy : y ≤ k) : a * x + d * y < k := by
  have hax := mul_lt_mul_of_pos_left hx ha
  have hdy := mul_le_mul_of_nonneg_left hy hd
  have hbase : a * k + d * k = k := by rw [← add_mul, had, one_mul]
  rw [← hbase]
  exact add_lt_add_of_lt_of_le hax hdy

theorem strictClippedTriangle_closure_eq_clippedTriangle
    {ui b : ℝ} (hui : ui < b) (hb0 : b < 0) :
    closure (strictClippedTriangle ui b) = clippedTriangle ui b := by
  apply subset_antisymm
  · apply closure_minimal ?_ (clippedTriangle_isCompact ui b).isClosed
    intro p hp
    rcases hp with ⟨⟨hui', huv, hv0⟩, hub⟩
    exact ⟨hui'.le, huv.le, hv0.le, hub.le⟩
  · intro p hp
    rcases hp with ⟨hpu, hpuv, hpv0, hpub⟩
    let q₀ : Point := ((ui + b) / 2, (ui + b) / 4)
    have hq₀ : q₀ ∈ strictClippedTriangle ui b := by
      change (ui < q₀.1 ∧ q₀.1 < q₀.2 ∧ q₀.2 < 0) ∧ q₀.1 < b
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> dsimp [q₀] <;> nlinarith
    let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let d : ℕ → ℝ := fun n => 1 - a n
    let γ : ℕ → Point := fun n => a n • q₀ + d n • p
    have haPos : ∀ n, 0 < a n := by
      intro n
      dsimp [a]
      positivity
    have haLe : ∀ n, a n ≤ 1 := by
      intro n
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      dsimp [a]
      rw [div_le_iff₀ (by linarith : 0 < (n : ℝ) + 1)]
      nlinarith
    have hdNonneg : ∀ n, 0 ≤ d n := by
      intro n
      dsimp [d]
      linarith [haLe n]
    have had : ∀ n, a n + d n = 1 := by
      intro n
      dsimp [d]
      ring
    have hγStrict : ∀ n, γ n ∈ strictClippedTriangle ui b := by
      intro n
      have h₁ := weighted_strictLower (haPos n) (hdNonneg n) (had n)
        hq₀.1.1 hpu
      have h₂ := weighted_order (haPos n) (hdNonneg n) hq₀.1.2.1 hpuv
      have h₃ := weighted_strictUpper (haPos n) (hdNonneg n) (had n)
        hq₀.1.2.2 hpv0
      have h₄ := weighted_strictUpper (haPos n) (hdNonneg n) (had n)
        hq₀.2 hpub
      change (ui < (γ n).1 ∧ (γ n).1 < (γ n).2 ∧ (γ n).2 < 0) ∧
        (γ n).1 < b
      simpa [γ, smul_eq_mul] using ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    have haTendsto : Tendsto a atTop (𝓝 0) := by
      simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hdTendsto : Tendsto d atTop (𝓝 1) := by
      have hConst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      have h := hConst.sub haTendsto
      simpa [d] using h
    have hγTendsto : Tendsto γ atTop (𝓝 p) := by
      have h₁ : Tendsto (fun n => a n • q₀) atTop (𝓝 ((0 : ℝ) • q₀)) :=
        haTendsto.smul_const q₀
      have h₂ : Tendsto (fun n => d n • p) atTop (𝓝 ((1 : ℝ) • p)) :=
        hdTendsto.smul_const p
      have h := h₁.add h₂
      simpa [γ] using h
    exact mem_closure_of_tendsto hγTendsto (Eventually.of_forall hγStrict)

end ExtensionPrinciple.Proofs
