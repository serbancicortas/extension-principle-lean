import ExtensionPrinciple.Proofs.DomainCalculus

/-! Actual-domain restriction. Source: latest TeX lines 58–117 and
1944–1963. Restricting a solution consumes its existing primitive laws;
no compact uniform bound or BV theorem is assumed or proved here. -/

namespace ExtensionPrinciple.Proofs

theorem domain_offAxis_subset {E D : TriangleDomain}
    (hED : E.points ⊆ D.points) : E.offAxis ⊆ D.offAxis := by
  intro p hp
  exact ⟨hED hp.1, hp.2⟩

theorem domain_uSlice_subset {E D : TriangleDomain}
    (hED : E.points ⊆ D.points) (v : ℝ) : E.uSlice v ⊆ D.uSlice v := by
  intro u hu
  exact hED hu

theorem domain_vSlice_subset {E D : TriangleDomain}
    (hED : E.points ⊆ D.points) (u : ℝ) : E.vSlice u ⊆ D.vSlice u := by
  intro v hv
  exact hED hv

theorem hasULaw_restrict {E D : TriangleDomain} {f rhs : ScalarField}
    {S T : Set Point} (hED : E.points ⊆ D.points) (hST : S ⊆ T)
    (hLaw : HasULaw D f rhs T) : HasULaw E f rhs S := by
  intro p hp
  exact (hLaw p (hST hp)).mono (domain_uSlice_subset hED p.2)

theorem hasVLaw_restrict {E D : TriangleDomain} {f rhs : ScalarField}
    {S T : Set Point} (hED : E.points ⊆ D.points) (hST : S ⊆ T)
    (hLaw : HasVLaw D f rhs T) : HasVLaw E f rhs S := by
  intro p hp
  exact (hLaw p (hST hp)).mono (domain_vSlice_subset hED p.1)

theorem source_solution_restrict {E D : TriangleDomain} {F : NullFields}
    (hED : E.points ⊆ D.points) (hSource : Internal.SourceSolution D F) :
    Internal.SourceSolution E F := by
  rcases hSource with ⟨⟨hLambda, hNu, hPhi, hTheta, hZeta⟩,
    ⟨hr, hm, hMu, haxis, hrpos⟩, hsigns,
    ⟨hru, hrv, hPhiU, hPhiV, hLambdaU, hNuV, hmu, hmv, hThetaU, hZetaV⟩⟩
  have hOff := domain_offAxis_subset hED
  refine ⟨⟨hLambda.mono hED, hNu.mono hED, hPhi.mono hED,
    hTheta.mono hED, hZeta.mono hED⟩, ?_, ?_, ?_⟩
  · exact ⟨hr.mono hED, hm.mono hED, hMu.mono hED,
      fun u hu => haxis u (hED hu), fun p hp => hrpos p (hOff hp)⟩
  · exact fun p hp => hsigns p (hED hp)
  · exact ⟨hasULaw_restrict hED hED hru,
      hasVLaw_restrict hED hED hrv,
      hasULaw_restrict hED hOff hPhiU,
      hasVLaw_restrict hED hOff hPhiV,
      hasULaw_restrict hED hOff hLambdaU,
      hasVLaw_restrict hED hOff hNuV,
      hasULaw_restrict hED hOff hmu,
      hasVLaw_restrict hED hOff hmv,
      hasULaw_restrict hED hOff hThetaU,
      hasVLaw_restrict hED hOff hZetaV⟩

end ExtensionPrinciple.Proofs
