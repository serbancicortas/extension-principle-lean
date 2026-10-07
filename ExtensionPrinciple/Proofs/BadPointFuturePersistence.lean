import ExtensionPrinciple.Proofs.RadiusEnvelopeBounds
import Mathlib.Topology.Order.LeftRightNhds

/-! Source continuity preserves a strict bad point at slightly later times,
latest TeX1842–1854. Ambient radius may vary continuously; the arbitrary
strict radius lower bound is retained, which suffices for the supremum limit. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_bad_point_future_persistence {ui ε t v ρ : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε)
    (hp : (t,v) ∈ (originalTriangle ui).points) (hBad : ε < mu F t v)
    (hRadius : ρ < F.r t v) :
    ∃ b : ℝ, t < b ∧ b < v ∧ ∀ s ∈ Set.Icc t b,
      (s,v) ∈ (originalTriangle ui).points ∧ ε < mu F s v ∧ ρ < F.r s v := by
  have hSource := hOriginal.2.1
  obtain ⟨huit,htv,ht0,hv0⟩ := (originalTriangle_mem_iff ui (t,v)).mp hp
  have hStrict : t < v := by
    by_contra hNot
    have hEq : t = v := le_antisymm htv (le_of_not_gt hNot)
    simp only [mu,ite_eq_left hEq] at hBad
    linarith
  let c := (t+v)/2
  have htc : t < c := by dsimp [c]; linarith
  have hcv : c < v := by dsimp [c]; linarith
  have hc0 : c < 0 := hcv.trans_le hv0
  have hMap : ∀ s ∈ Set.Icc t c, (s,v) ∈ (originalTriangle ui).points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s,v)).mpr
      ⟨huit.trans hs.1,hs.2.trans hcv.le,hs.2.trans_lt hc0,hv0⟩
  have hMuCont : ContinuousOn (fun s => mu F s v) (Set.Icc t c) :=
    hSource.2.1.2.2.1.comp (continuousOn_id.prodMk continuousOn_const) hMap
  have hRCont := source_radius_continuousOn_uSegment hSource huit hc0 hcv.le hv0
  have hMuGood := (hMuCont t ⟨le_rfl,htc.le⟩).eventually (eventually_gt_nhds hBad)
  have hRGood := (hRCont t ⟨le_rfl,htc.le⟩).eventually (eventually_gt_nhds hRadius)
  have hGood : {s : ℝ | s ∈ Set.Icc t c ∧ ε < mu F s v ∧ ρ < F.r s v} ∈ 𝓝[≥] t := by
    rw [← nhdsWithin_Icc_eq_nhdsGE htc]
    have hSelf : ∀ᶠ s in 𝓝[Set.Icc t c] t, s ∈ Set.Icc t c := self_mem_nhdsWithin
    exact hSelf.and (hMuGood.and hRGood)
  obtain ⟨b,htb,hAll⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hGood
  have hb : b ∈ Set.Icc t c := (hAll ⟨htb.le,le_rfl⟩).1
  refine ⟨b,htb,hb.2.trans_lt hcv,?_⟩
  intro s hs
  obtain ⟨hs',hMu,hR⟩ := hAll hs
  exact ⟨hMap s hs',hMu,hR⟩

end ExtensionPrinciple.Proofs
