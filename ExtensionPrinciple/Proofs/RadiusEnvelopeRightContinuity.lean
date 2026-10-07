import ExtensionPrinciple.Proofs.BadPointFuturePersistence
import Mathlib.Topology.Order.Basic

/-! Source right-continuity of the certified radius supremum, latest
TeX1842–1854. Strict lower radii persist on actual future point segments;
no regular-boundary carrier or envelope-continuity premise is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem source_radiusEnvelope_right_continuous {ui ε late u : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hBad : Internal.ArbitrarilyLateBadPoints ui F ε) (hu : u ∈ Set.Ico late 0) :
    ContinuousWithinAt (Internal.radiusEnvelope ui F ε)
      (Set.Ici u ∩ Set.Ico late 0) u := by
  have huOriginal : u ∈ Set.Ico ui 0 := ⟨hLate.trans hu.1,hu.2⟩
  obtain ⟨hNonempty,hBdd,_,_⟩ := source_radiusEnvelope_positive_bounded
    hOriginal hε huOriginal hBad
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨ρ,hMember,haρ⟩ := exists_lt_of_lt_csSup hNonempty ha
    obtain ⟨t,v,hp,hut,hExcess,hρ⟩ := hMember
    have hRadius : a < F.r t v := by rwa [hρ] at haρ
    obtain ⟨b,htb,_,hPersist⟩ := source_bad_point_future_persistence
      hOriginal hε hp hExcess hRadius
    have hub : u < b := hut.trans_lt htb
    have hNear : ∀ᶠ s in 𝓝[Set.Ici u ∩ Set.Ico late 0] u, s < b :=
      (eventually_lt_nhds hub).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hNear] with s hs hsb
    have hsOriginal : s ∈ Set.Ico ui 0 := ⟨hLate.trans hs.2.1,hs.2.2⟩
    obtain ⟨_,hsBdd,_,_⟩ := source_radiusEnvelope_positive_bounded
      hOriginal hε hsOriginal hBad
    by_cases hst : s ≤ t
    · have hρs : F.r t v ∈ Internal.badRadii ui F ε s :=
        ⟨t,v,hp,hst,hExcess,rfl⟩
      exact hRadius.trans_le (le_csSup hsBdd hρs)
    · obtain ⟨hps,hMu,hR⟩ := hPersist s ⟨(lt_of_not_ge hst).le,hsb.le⟩
      have hρs : F.r s v ∈ Internal.badRadii ui F ε s :=
        ⟨s,v,hps,le_rfl,hMu,rfl⟩
      exact hR.trans_le (le_csSup hsBdd hρs)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsOriginal : s ∈ Set.Ico ui 0 := ⟨hLate.trans hs.2.1,hs.2.2⟩
    exact (source_radiusEnvelope_antitoneOn hOriginal hε hBad
      huOriginal hsOriginal hs.1).trans_lt hb

end ExtensionPrinciple.Proofs
