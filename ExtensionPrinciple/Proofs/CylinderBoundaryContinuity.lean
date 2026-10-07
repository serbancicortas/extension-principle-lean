import ExtensionPrinciple.Proofs.DomainJointRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Proofs.GenericRadiusMonotonicity
import ExtensionPrinciple.Internal.CylinderChart
import Mathlib.Topology.Homeomorph.Lemmas

/-! A valid source cylinder has a continuous radius-level boundary on its
specified interval. The proof uses only source regularity/signs and the
literal level-set predicate. Source: latest TeX lines 433–438, 487–492. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Topology

private theorem generic_offAxis_coordinate_bounds {D : TriangleDomain} {p : Point}
    (hp : p ∈ D.offAxis) :
    D.initial ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D.endpoint := by
  have hpPoints := hp.1
  constructor
  · exact hpPoints.1
  constructor
  · exact hp.2
  · cases hFuture : D.future with
    | punctured =>
        have hp' : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧
            p.1 < D.endpoint ∧ p.2 ≤ D.endpoint := by
          simpa [TriangleDomain.points, hFuture] using hpPoints
        exact hp'.2.2.2
    | closed =>
        have hp' : D.initial ≤ p.1 ∧ p.1 ≤ p.2 ∧
            p.1 ≤ D.endpoint ∧ p.2 ≤ D.endpoint := by
          simpa [TriangleDomain.points, hFuture] using hpPoints
        exact hp'.2.2.2

/-- The level-set boundary selected by a valid cylinder is continuous on its
stated compact interval. No assertion is made about values outside it. -/
theorem radiusCylinder_boundary_continuousOn {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ContinuousOn C.boundary (Set.Icc C.a0 C.a1) := by
  let I := Set.Icc C.a0 C.a1
  have ha01 : C.a0 < C.a1 := hC.1
  have hBoundary := hC.2.2
  have hAtStart := hBoundary C.a0 ⟨le_rfl, ha01.le⟩
  have hStartBounds := generic_offAxis_coordinate_bounds hAtStart.1
  have hAtEnd := hBoundary C.a1 ⟨ha01.le, le_rfl⟩
  have hEndBounds := generic_offAxis_coordinate_bounds hAtEnd.1
  have hInitial : D.initial ≤ C.a0 := hStartBounds.1
  have hEndpoint : C.a1 < D.endpoint := lt_of_lt_of_le hEndBounds.2.1 hEndBounds.2.2
  let K : Set Point :=
    (Set.Icc C.a0 C.a1 ×ˢ Set.Icc C.a0 D.endpoint) ∩ {p : Point | p.1 ≤ p.2}
  have hKCompact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (by fun_prop : Continuous fun p : Point => p.1)
        (by fun_prop : Continuous fun p : Point => p.2))
  have hKsub : K ⊆ D.points := by
    intro p hp
    rcases hp with ⟨⟨hu, hv⟩, huv⟩
    have hInitialU : D.initial ≤ p.1 := hInitial.trans hu.1
    have hUEndpoint : p.1 < D.endpoint := lt_of_le_of_lt hu.2 hEndpoint
    cases hFuture : D.future with
    | punctured =>
        simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq]
        exact ⟨hInitialU, huv, hUEndpoint, hv.2⟩
    | closed =>
        simp only [TriangleDomain.points, hFuture, Set.mem_setOf_eq]
        exact ⟨hInitialU, huv, hUEndpoint.le, hv.2⟩
  have hRadiusContinuous : ContinuousOn (fun p : Point => F.r p.1 p.2) K :=
    hSource.2.1.1.mono hKsub
  let G : Set Point := K ∩ {p : Point | F.r p.1 p.2 = C.radius}
  have hGClosed : IsClosed G := by
    dsimp [G]
    exact hRadiusContinuous.preimage_isClosed_of_isClosed
      hKCompact.isClosed isClosed_singleton
  have hGCompact : IsCompact G :=
    hKCompact.of_isClosed_subset hGClosed (by intro p hp; exact hp.1)
  have hBoundaryPoint : ∀ u ∈ I,
      (u, C.boundary u) ∈ G := by
    intro u hu
    have hFace := hBoundary u hu
    have hBounds := generic_offAxis_coordinate_bounds hFace.1
    have huBox : u ∈ Set.Icc C.a0 C.a1 := hu
    have hvBox : C.boundary u ∈ Set.Icc C.a0 D.endpoint :=
      ⟨hu.1.trans hBounds.2.1.le, hBounds.2.2⟩
    refine ⟨?_, hFace.2⟩
    exact ⟨⟨huBox, hvBox⟩, hBounds.2.1.le⟩
  let π : G → I := fun p => ⟨p.1.1, p.2.1.1.1⟩
  have hπContinuous : Continuous π := by
    exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
      (fun p => p.2.1.1.1)
  have hπSurjective : Function.Surjective π := by
    intro x
    have hFace := hBoundary x.1 x.2
    have hBounds := generic_offAxis_coordinate_bounds hFace.1
    have hvLower : C.a0 ≤ C.boundary x.1 := x.2.1.trans hBounds.2.1.le
    have hpK : (x.1, C.boundary x.1) ∈ K :=
      ⟨⟨x.2, ⟨hvLower, hBounds.2.2⟩⟩, hBounds.2.1.le⟩
    have hpG : (x.1, C.boundary x.1) ∈ G := ⟨hpK, hFace.2⟩
    refine ⟨⟨(x.1, C.boundary x.1), hpG⟩, ?_⟩
    apply Subtype.ext
    rfl
  have hπInjective : Function.Injective π := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val hpq
    · have hu : p.1.1 = q.1.1 := congrArg Subtype.val hpq
      have hpInterval := p.2.1.1.1
      have huEnd : p.1.1 < D.endpoint := lt_of_le_of_lt hpInterval.2 hEndpoint
      have hStrict := source_radius_outgoing_strictMonoOn_domain hSource
        (hInitial.trans hpInterval.1) huEnd
      have hpV : p.1.2 ∈ Set.Icc p.1.1 D.endpoint :=
        ⟨p.2.1.2, p.2.1.1.2.2⟩
      have hqV' : q.1.2 ∈ Set.Icc q.1.1 D.endpoint :=
        ⟨q.2.1.2, q.2.1.1.2.2⟩
      have hqV : q.1.2 ∈ Set.Icc p.1.1 D.endpoint := by
        simpa only [hu] using hqV'
      have hRadiusP := p.2.2
      have hRadiusQ := q.2.2
      change F.r p.1.1 p.1.2 = C.radius at hRadiusP
      change F.r q.1.1 q.1.2 = C.radius at hRadiusQ
      have hRadiusQ' : F.r p.1.1 q.1.2 = C.radius := by
        simpa only [hu] using hRadiusQ
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hRadiusLt := hStrict hpV hqV hlt
        rw [hRadiusP, hRadiusQ'] at hRadiusLt
        exact (lt_irrefl _ hRadiusLt)
      · have hRadiusLt := hStrict hqV hpV hgt
        rw [hRadiusQ', hRadiusP] at hRadiusLt
        exact (lt_irrefl _ hRadiusLt)
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hGCompact
  have hπHomeomorph : IsHomeomorph π :=
    (isHomeomorph_iff_continuous_bijective).2
      ⟨hπContinuous, ⟨hπInjective, hπSurjective⟩⟩
  obtain ⟨e, he⟩ := (isHomeomorph_iff_exists_homeomorph).mp hπHomeomorph
  have hInverseSecondContinuous : Continuous (fun x : I => (e.symm x).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)
  have hBoundaryInverse : I.domRestrict C.boundary =
      fun x : I => (e.symm x).1.2 := by
    funext x
    have hpG := hBoundaryPoint x.1 x.2
    let p : G := ⟨(x.1, C.boundary x.1), hpG⟩
    have hπp : π p = x := by
      apply Subtype.ext
      rfl
    have hInv : e.symm x = p := by
      apply e.injective
      calc
        e (e.symm x) = x := e.apply_symm_apply x
        _ = π p := hπp.symm
        _ = e p := (congrFun he p).symm
    change C.boundary x.1 = (e.symm x).1.2
    exact (congrArg Prod.snd (congrArg Subtype.val hInv)).symm
  rw [continuousOn_iff_continuous_domRestrict, hBoundaryInverse]
  exact hInverseSecondContinuous

end ExtensionPrinciple.Proofs
