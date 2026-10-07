import ExtensionPrinciple.Proofs.BasicCalculus

/-! Compact-domain geometry and local C¹ bounds on actual closed restrictions. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Topology

theorem closedTriangle_points_eq_box_inter_halfspace (a b : ℝ) :
    (closedTriangle a b).points =
      (Set.Icc a b ×ˢ Set.Icc a b) ∩ {p : Point | p.1 ≤ p.2} := by
  ext p
  rcases p with ⟨u, v⟩
  change (a ≤ u ∧ u ≤ v ∧ u ≤ b ∧ v ≤ b) ↔
    ((a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b)) ∧ u ≤ v
  constructor
  · rintro ⟨hau, huv, hub, hvb⟩
    exact ⟨⟨⟨hau, hub⟩, ⟨le_trans hau huv, hvb⟩⟩, huv⟩
  · rintro ⟨⟨⟨hau, hub⟩, ⟨_, hvb⟩⟩, huv⟩
    exact ⟨hau, huv, hub, hvb⟩

theorem closedTriangle_points_compact (a b : ℝ) :
    IsCompact (closedTriangle a b).points := by
  rw [closedTriangle_points_eq_box_inter_halfspace]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)

theorem closedTriangle_subset_originalTriangle {ui b : ℝ} (hb0 : b < 0) :
    (closedTriangle ui b).points ⊆ (originalTriangle ui).points := by
  intro p hp
  simp only [TriangleDomain.points, closedTriangle] at hp
  rcases hp with ⟨hui, huv, _, hvb⟩
  apply (originalTriangle_mem_iff ui p).mpr
  exact ⟨hui, huv, lt_of_le_of_lt huv (lt_of_le_of_lt hvb hb0),
    le_trans hvb (le_of_lt hb0)⟩

theorem originalTriangle_points_convex (ui : ℝ) :
    Convex ℝ (originalTriangle ui).points := by
  rw [convex_iff_forall_pos]
  intro x hx y hy c d hc hd hcd
  rcases (originalTriangle_mem_iff ui x).mp hx with
    ⟨hxu, hxuv, hxu0, hxv0⟩
  rcases (originalTriangle_mem_iff ui y).mp hy with
    ⟨hyu, hyv, hyu0, hyv0⟩
  have hfst : (c • x + d • y).1 = c * x.1 + d * y.1 := by simp [smul_eq_mul]
  have hsnd : (c • x + d • y).2 = c * x.2 + d * y.2 := by simp [smul_eq_mul]
  apply (originalTriangle_mem_iff ui (c • x + d • y)).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfst]
    have hcx := mul_le_mul_of_nonneg_left hxu (le_of_lt hc)
    have hdy := mul_le_mul_of_nonneg_left hyu (le_of_lt hd)
    nlinarith
  · rw [hfst, hsnd]
    have hcx := mul_le_mul_of_nonneg_left hxuv (le_of_lt hc)
    have hdy := mul_le_mul_of_nonneg_left hyv (le_of_lt hd)
    linarith
  · rw [hfst]
    have hcx : c * x.1 < 0 := mul_neg_of_pos_of_neg hc hxu0
    have hdy : d * y.1 < 0 := mul_neg_of_pos_of_neg hd hyu0
    linarith
  · rw [hsnd]
    have hcx := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hxv0
    have hdy := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) hyv0
    linarith

theorem originalTriangle_points_uniqueDiffOn {ui : ℝ} (hui0 : ui < 0) :
    UniqueDiffOn ℝ (originalTriangle ui).points := by
  apply uniqueDiffOn_convex (originalTriangle_points_convex ui)
  let S : Set Point :=
    {p | ui < p.1 ∧ p.1 < p.2 ∧ p.2 < 0}
  have hSOpen : IsOpen S := by
    change IsOpen
      ({p : Point | ui < p.1} ∩
        ({p : Point | p.1 < p.2} ∩ {p : Point | p.2 < 0}))
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hSSub : S ⊆ (originalTriangle ui).points := by
    intro p hp
    rcases hp with ⟨hup, huv, hv0⟩
    exact (originalTriangle_mem_iff ui p).mpr
      ⟨hup.le, huv.le, lt_trans huv hv0, hv0.le⟩
  let p : Point := (ui / 2, ui / 4)
  have hpS : p ∈ S := by
    dsimp [p, S]
    refine ⟨by nlinarith [hui0], ?_⟩
    exact ⟨by nlinarith [hui0], by nlinarith [hui0]⟩
  have hSnhds : S ∈ 𝓝 p := hSOpen.mem_nhds hpS
  have hpInterior : p ∈ interior (originalTriangle ui).points :=
    (mem_interior_iff_mem_nhds).2 (Filter.mem_of_superset hSnhds hSSub)
  exact ⟨p, hpInterior⟩

theorem source_closedTriangle_BVC1ClassBounds {ui b : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ b) (hb0 : b < 0) :
    BVC1ClassBounds (closedTriangle ui b) F := by
  let K := (closedTriangle ui b).points
  have hCompact : IsCompact K := closedTriangle_points_compact ui b
  have hSub : K ⊆ (originalTriangle ui).points :=
    closedTriangle_subset_originalTriangle hb0
  have hNonempty : K.Nonempty := by
    refine ⟨(ui, ui), ?_⟩
    simp [K, TriangleDomain.points, closedTriangle, hui]
  have hNuCont : ContinuousOn (fun p : Point => F.nu p.1 p.2) K :=
    hSource.1.2.1.continuousOn.mono hSub
  have hLambdaCont : ContinuousOn (fun p : Point => F.lambda p.1 p.2) K :=
    hSource.1.1.continuousOn.mono hSub
  rcases hCompact.exists_isMinOn hNonempty hNuCont with ⟨pn, hpn, hNuMin⟩
  rcases hCompact.exists_isMinOn hNonempty hLambdaCont with ⟨pl, hpl, hLambdaMin⟩
  have hLambdaPos : 0 < F.lambda pl.1 pl.2 :=
    (hSource.2.2.1 pl (hSub hpl)).1
  refine ⟨⟨F.nu pn.1 pn.2, ?_⟩,
    ⟨F.lambda pl.1 pl.2, hLambdaPos, ?_⟩⟩
  · intro p hp
    exact hNuMin hp
  · intro p hp
    exact hLambdaMin hp

end ExtensionPrinciple.Proofs
