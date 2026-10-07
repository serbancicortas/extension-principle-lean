import ExtensionPrinciple.Proofs.SourceTranslation
import ExtensionPrinciple.Proofs.TranslationRoundtrip
import ExtensionPrinciple.Proofs.JointMassBoundary

/-! Generic-domain regularity away from the future corner. Source: latest TeX
58–117, 379–415 and 801–893. The punctured part is normalized to endpoint zero;
regularity on positive-radius loci does not assume regularity at a missing centre. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem puncturedTriangle_subset_domain (D : TriangleDomain) :
    (puncturedTriangle D.initial D.endpoint).points ⊆ D.points := by
  rcases D with ⟨a, b, future⟩
  cases future <;> intro p hp
  · exact hp
  · exact ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩

theorem puncturedTriangle_mem_nhdsWithin_offAxis {D : TriangleDomain}
    {p : Point} (hp : p ∈ D.offAxis) :
    (puncturedTriangle D.initial D.endpoint).points ∈ 𝓝[D.offAxis] p := by
  have hv : p.2 ≤ D.endpoint := by
    rcases D with ⟨a, b, future⟩
    cases future <;> exact hp.1.2.2.2
  have hu : p.1 < D.endpoint := lt_of_lt_of_le hp.2 hv
  have hOpen : IsOpen {q : Point | q.1 < D.endpoint} :=
    isOpen_lt continuous_fst continuous_const
  have hInter : D.offAxis ∩ {q : Point | q.1 < D.endpoint} ∈ 𝓝[D.offAxis] p :=
    inter_mem_nhdsWithin _ (hOpen.mem_nhds hu)
  apply Filter.mem_of_superset hInter
  intro q hq
  have hqv : q.2 ≤ D.endpoint := by
    rcases D with ⟨a, b, future⟩
    cases future <;> exact hq.1.1.2.2.2
  exact ⟨hq.1.1.1, hq.1.1.2.1, hq.2, hqv⟩

/-- Joint radius and mass regularity on the punctured part is obtained by
restriction and translation, without any additional regularity hypothesis. -/
theorem source_radius_mass_C1On_puncturedPart {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) :
    C1On (puncturedTriangle D.initial D.endpoint) F.r ∧
      C1On (puncturedTriangle D.initial D.endpoint) F.m := by
  let E := puncturedTriangle D.initial D.endpoint
  have hSourceE : Internal.SourceSolution E F :=
    source_solution_restrict (puncturedTriangle_subset_domain D) hSource
  have hSourceZero : Internal.SourceSolution
      (originalTriangle (D.initial - D.endpoint)) (translatedFields D.endpoint F) := by
    simpa only [E, translatedDomain_endpoint_normalization] using
      source_solution_translated D.endpoint hSourceE
  have hRadius : C1On (translatedDomain D.endpoint E)
      (translatedField D.endpoint F.r) := by
    simpa only [E, translatedDomain_endpoint_normalization, translatedFields] using
      source_radius_C1On_originalTriangle hSourceZero
  have hMass : C1On (translatedDomain D.endpoint E)
      (translatedField D.endpoint F.m) := by
    simpa only [E, translatedDomain_endpoint_normalization, translatedFields] using
      source_mass_C1On_originalTriangle hSourceZero
  constructor
  · simpa only [translatedDomain_roundtrip, translatedField_roundtrip] using
      translatedField_C1On (-D.endpoint) hRadius
  · simpa only [translatedDomain_roundtrip, translatedField_roundtrip] using
      translatedField_C1On (-D.endpoint) hMass

/-- Positive-radius domain points lie locally in the punctured part, including
its regular future face. No differentiability at the future corner is asserted. -/
theorem source_radius_mass_C1On_offAxis {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) :
    ContDiffOn ℝ 1 (fun p : Point => F.r p.1 p.2) D.offAxis ∧
      ContDiffOn ℝ 1 (fun p : Point => F.m p.1 p.2) D.offAxis := by
  obtain ⟨hRadius, hMass⟩ := source_radius_mass_C1On_puncturedPart hSource
  have hMem : ∀ p ∈ D.offAxis,
      p ∈ (puncturedTriangle D.initial D.endpoint).points := by
    intro p hp
    have hv : p.2 ≤ D.endpoint := by
      rcases D with ⟨a, b, future⟩
      cases future <;> exact hp.1.2.2.2
    exact ⟨hp.1.1, hp.1.2.1, lt_of_lt_of_le hp.2 hv, hv⟩
  constructor <;> intro p hp
  · exact (hRadius p (hMem p hp)).mono_of_mem_nhdsWithin
      (puncturedTriangle_mem_nhdsWithin_offAxis hp)
  · exact (hMass p (hMem p hp)).mono_of_mem_nhdsWithin
      (puncturedTriangle_mem_nhdsWithin_offAxis hp)

end ExtensionPrinciple.Proofs
