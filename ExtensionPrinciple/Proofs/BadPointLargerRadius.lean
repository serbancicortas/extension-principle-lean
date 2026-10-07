import ExtensionPrinciple.Proofs.RadiusEnvelopeBounds
import Mathlib.Topology.Order.LeftRightNhds

/-! A strict bad point before the terminal face persists at a slightly larger
outgoing radius, latest TeX1854–1858. Source continuity and the proved positive
radius derivative supply this fact; it is not a curve hypothesis. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_bad_point_larger_radius {ui ε t v : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hp : (t,v) ∈ (originalTriangle ui).points)
    (hv : v < 0) (hBad : ε < mu F t v) :
    ∃ w : ℝ, v < w ∧ w < 0 ∧ (t,w) ∈ (originalTriangle ui).points ∧
      ε < mu F t w ∧ F.r t v < F.r t w := by
  have hSource := hOriginal.2.1
  obtain ⟨huit,htv,ht0,hv0⟩ := (originalTriangle_mem_iff ui (t,v)).mp hp
  let c := v/2
  have hvc : v < c := by dsimp [c]; linarith
  have hc0 : c < 0 := by dsimp [c]; linarith
  have hMap : ∀ w ∈ Set.Icc v c, (t,w) ∈ (originalTriangle ui).points := by
    intro w hw
    exact (originalTriangle_mem_iff ui (t,w)).mpr
      ⟨huit,htv.trans hw.1,ht0,hw.2.trans hc0.le⟩
  have hMuCont : ContinuousOn (fun w => mu F t w) (Set.Icc v c) :=
    hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hMap
  have hMuGood := (hMuCont v ⟨le_rfl,hvc.le⟩).eventually (eventually_gt_nhds hBad)
  have hGood : {w : ℝ | w ∈ Set.Icc v c ∧ ε < mu F t w} ∈ 𝓝[≥] v := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hvc]
    have hSelf : ∀ᶠ w in 𝓝[Set.Icc v c] v, w ∈ Set.Icc v c := self_mem_nhdsWithin
    exact hSelf.and hMuGood
  obtain ⟨w,hvw,hAll⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hGood
  obtain ⟨hw,hMu⟩ := hAll ⟨hvw.le,le_rfl⟩
  refine ⟨w,hvw,hw.2.trans_lt hc0,hMap w hw,hMu,?_⟩
  exact radius_outgoing_strictMonoOn hSource huit ht0
    ⟨htv,hv0⟩ ⟨htv.trans hw.1,hw.2.trans hc0.le⟩ hvw

end ExtensionPrinciple.Proofs
