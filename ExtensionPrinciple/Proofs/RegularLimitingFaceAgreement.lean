import ExtensionPrinciple.StatementInterface

/-! Continuity supplies agreement on the regular portion of the limiting face.
Source: latest TeX 1960–1962. Both continuous functions are used only on the
closed carriers explicitly supplied by the source. The missing corner is not
included in the conclusion. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- Agreement on the strict interior of a punctured triangle extends to its
regular limiting face by continuity from the left on the actual vertical slice. -/
theorem continuous_agreement_on_punctured_limiting_face
    {b w₁ : ℝ} (hb : 0 < b) (hbw₁ : b < w₁)
    {f g : Point → ℝ}
    (hf : ContinuousOn f (puncturedTriangle 0 b).points)
    (hg : ContinuousOn g (closedTriangle 0 w₁).points)
    (hInterior : ∀ p ∈ (puncturedTriangle 0 b).points,
      p.2 < b → f p = g p) :
    ∀ p ∈ (puncturedTriangle 0 b).points, f p = g p := by
  intro p hp
  rcases p with ⟨U, V⟩
  simp only [TriangleDomain.points, puncturedTriangle] at hp
  rcases hp with ⟨hU₀, hUV, hUb, hVb⟩
  by_cases hV : V < b
  · exact hInterior (U, V)
      (by simp only [TriangleDomain.points, puncturedTriangle]; exact ⟨hU₀,hUV,hUb,hVb⟩)
      hV
  · have hVeq : V = b := le_antisymm hVb (le_of_not_gt hV)
    subst V
    have hFaceNonempty : U < b := hUb
    have hFMaps : Set.MapsTo (fun x : ℝ => (U, x)) (Set.Icc U b)
        (puncturedTriangle 0 b).points := by
      intro x hx
      simp only [TriangleDomain.points, puncturedTriangle]
      exact ⟨hU₀, hx.1, hFaceNonempty, hx.2⟩
    have hGMaps : Set.MapsTo (fun x : ℝ => (U, x)) (Set.Icc U b)
        (closedTriangle 0 w₁).points := by
      intro x hx
      simp only [TriangleDomain.points, closedTriangle]
      exact ⟨hU₀, hx.1, le_trans hx.1 (le_trans hx.2 hbw₁.le),
        le_trans hx.2 hbw₁.le⟩
    have hFContinuous : ContinuousOn (fun x : ℝ => f (U, x)) (Set.Icc U b) :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) hFMaps
    have hGContinuous : ContinuousOn (fun x : ℝ => g (U, x)) (Set.Icc U b) :=
      hg.comp (continuousOn_const.prodMk continuousOn_id) hGMaps
    have hEqualIco : ∀ x ∈ Set.Ico U b, f (U, x) = g (U, x) := by
      intro x hx
      have hxIcc : x ∈ Set.Icc U b := ⟨hx.1, hx.2.le⟩
      exact hInterior (U, x) (hFMaps hxIcc) hx.2
    have hClosure : b ∈ closure (Set.Ico U b) := by
      rw [closure_Ico hFaceNonempty.ne]
      exact ⟨hFaceNonempty.le, le_rfl⟩
    letI : NeBot (𝓝[Set.Ico U b] b) :=
      mem_closure_iff_nhdsWithin_neBot.mp hClosure
    have hLimF : Tendsto (fun x : ℝ => f (U, x))
        (𝓝[Set.Ico U b] b) (𝓝 (f (U, b))) :=
      ((hFContinuous b ⟨hFaceNonempty.le, le_rfl⟩).mono
        Set.Ico_subset_Icc_self).tendsto
    have hLimG : Tendsto (fun x : ℝ => g (U, x))
        (𝓝[Set.Ico U b] b) (𝓝 (g (U, b))) :=
      ((hGContinuous b ⟨hFaceNonempty.le, le_rfl⟩).mono
        Set.Ico_subset_Icc_self).tendsto
    have hEqualEventually :
        (fun x : ℝ => f (U, x)) =ᶠ[𝓝[Set.Ico U b] b]
          (fun x : ℝ => g (U, x)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hEqualIco x hx
    have hLimGtoF : Tendsto (fun x : ℝ => g (U, x))
        (𝓝[Set.Ico U b] b) (𝓝 (f (U, b))) :=
      hLimF.congr' hEqualEventually
    exact tendsto_nhds_unique hLimGtoF hLimG

end ExtensionPrinciple.Proofs
