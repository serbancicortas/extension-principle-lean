import ExtensionPrinciple.Internal.CylinderSelection
import ExtensionPrinciple.Proofs.TerminalConeMonotonicity
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Certified bad-radius supremum and mass bound, latest TeX1830–1840.
Nonemptiness and boundedness are proved from actual late bad points and
source mass monotonicity; no uncertified sSup is consumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

private theorem bad_point_offAxis {ui ε t v : ℝ} {F : NullFields}
    (hε : 0 < ε) (hp : (t,v) ∈ (originalTriangle ui).points)
    (hBad : ε < mu F t v) : (t,v) ∈ (originalTriangle ui).offAxis := by
  obtain ⟨huit,htv,ht0,hv0⟩ := (originalTriangle_mem_iff ui (t,v)).mp hp
  have hStrict : t < v := by
    by_contra hNot
    have hEq : t = v := le_antisymm htv (le_of_not_gt hNot)
    simp only [mu,ite_eq_left hEq] at hBad
    linarith
  exact (originalTriangle_offAxis_mem_iff ui (t,v)).mpr ⟨huit,hStrict,hv0⟩

theorem source_bad_point_radius_upper {ui ε u t v : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε)
    (hu : u ∈ Set.Ico ui 0) (hp : (t,v) ∈ (originalTriangle ui).points)
    (hut : u ≤ t) (hBad : ε < mu F t v) :
    0 < F.r t v ∧ F.r t v < 2*F.m u 0/ε := by
  have hSource := hOriginal.2.1
  have hOff := bad_point_offAxis hε hp hBad
  obtain ⟨huit,htv,ht0,hv0⟩ := (originalTriangle_mem_iff ui (t,v)).mp hp
  have hr := hSource.2.1.2.2.2.2 (t,v) hOff
  have hOut := mass_outgoing_monotoneOn hSource huit ht0
    ⟨htv,hv0⟩ ⟨ht0.le,le_rfl⟩ hv0
  have hIn := source_terminal_mass_antitoneOn hOriginal hu ⟨huit,ht0⟩ hut
  have hRatio := mu_eq_mass_ratio_on hSource hp
  rw [hRatio] at hBad
  have hNumerator := (lt_div_iff₀ hr).mp hBad
  refine ⟨hr,(lt_div_iff₀ hε).2 ?_⟩
  nlinarith only [hNumerator,hOut,hIn]

theorem source_radiusEnvelope_positive_bounded {ui ε u : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε)
    (hu : u ∈ Set.Ico ui 0)
    (hBad : Internal.ArbitrarilyLateBadPoints ui F ε) :
    (Internal.badRadii ui F ε u).Nonempty ∧
    BddAbove (Internal.badRadii ui F ε u) ∧
    0 < Internal.radiusEnvelope ui F ε u ∧
    Internal.radiusEnvelope ui F ε u ≤ 2*F.m u 0/ε := by
  obtain ⟨t,v,hp,hut,hExcess⟩ := hBad u hu.1 hu.2
  have hMember : F.r t v ∈ Internal.badRadii ui F ε u :=
    ⟨t,v,hp,hut.le,hExcess,rfl⟩
  have hNonempty : (Internal.badRadii ui F ε u).Nonempty := ⟨_,hMember⟩
  have hBound : ∀ ρ ∈ Internal.badRadii ui F ε u, ρ ≤ 2*F.m u 0/ε := by
    intro ρ hρ
    obtain ⟨t',v',hp',hut',hBad',hEq⟩ := hρ
    rw [hEq]
    exact (source_bad_point_radius_upper hOriginal hε hu hp' hut' hBad').2.le
  have hBdd : BddAbove (Internal.badRadii ui F ε u) := ⟨_,hBound⟩
  exact ⟨hNonempty,hBdd,
    (source_bad_point_radius_upper hOriginal hε hu hp hut.le hExcess).1.trans_le
      (le_csSup hBdd hMember),csSup_le hNonempty hBound⟩

theorem source_radiusEnvelope_antitoneOn {ui ε : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε)
    (hBad : Internal.ArbitrarilyLateBadPoints ui F ε) :
    AntitoneOn (Internal.radiusEnvelope ui F ε) (Set.Ico ui 0) := by
  intro a ha b hb hab
  obtain ⟨_,hBdd,_,_⟩ := source_radiusEnvelope_positive_bounded hOriginal hε ha hBad
  obtain ⟨hNonempty,_,_,_⟩ := source_radiusEnvelope_positive_bounded hOriginal hε hb hBad
  apply csSup_le_csSup hBdd hNonempty
  intro ρ hρ
  obtain ⟨t,v,hp,hbt,hBad',hEq⟩ := hρ
  exact ⟨t,v,hp,hab.trans hbt,hBad',hEq⟩

end ExtensionPrinciple.Proofs
