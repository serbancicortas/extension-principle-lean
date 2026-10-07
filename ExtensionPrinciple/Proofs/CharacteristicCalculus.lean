import ExtensionPrinciple.Proofs.BasicCalculus

/-! Reusable characteristic FTC tools. The set inclusions and continuity
certificates are ordinary calculus premises for consumers to prove from their
source-domain geometry and regularity. No source estimate or solution bound is
packaged here. The source motivation is TeX lines 332–355 and 379–415. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

/-- Integrate a source ULaw along a compact segment of its actual slice.
Continuity of the right-hand side supplies interval integrability internally. -/
theorem intervalIntegral_of_hasULaw
    {D : TriangleDomain} {f rhs : ScalarField} {S : Set Point}
    {a b v : ℝ} (hab : a ≤ b)
    (hSlice : Set.Icc a b ⊆ D.uSlice v)
    (hSegment : ∀ u ∈ Set.Icc a b, (u, v) ∈ S)
    (hf : ContinuousOn (fun u => f u v) (Set.Icc a b))
    (hRhs : ContinuousOn (fun u => rhs u v) (Set.Icc a b))
    (hLaw : HasULaw D f rhs S) :
    f b v - f a v = ∫ u in a..b, rhs u v := by
  have hIntegrable : IntervalIntegrable (fun u => rhs u v) volume a b :=
    hRhs.intervalIntegrable_of_Icc hab
  have hDerivative : ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun u => f u v) (rhs u v) u := by
    intro u hu
    have hSliceNhds : D.uSlice v ∈ 𝓝 u :=
      Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2) fun x hx =>
        hSlice ⟨hx.1.le, hx.2.le⟩
    have hWithin := hLaw (u, v) (hSegment u ⟨hu.1.le, hu.2.le⟩)
    exact hWithin.hasDerivAt hSliceNhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hf hDerivative hIntegrable
  exact hFTC.symm

/-- Integrate a source VLaw along a compact segment of its actual slice.
Continuity of the right-hand side supplies interval integrability internally. -/
theorem intervalIntegral_of_hasVLaw
    {D : TriangleDomain} {f rhs : ScalarField} {S : Set Point}
    {a b u : ℝ} (hab : a ≤ b)
    (hSlice : Set.Icc a b ⊆ D.vSlice u)
    (hSegment : ∀ v ∈ Set.Icc a b, (u, v) ∈ S)
    (hf : ContinuousOn (fun v => f u v) (Set.Icc a b))
    (hRhs : ContinuousOn (fun v => rhs u v) (Set.Icc a b))
    (hLaw : HasVLaw D f rhs S) :
    f u b - f u a = ∫ v in a..b, rhs u v := by
  have hIntegrable : IntervalIntegrable (fun v => rhs u v) volume a b :=
    hRhs.intervalIntegrable_of_Icc hab
  have hDerivative : ∀ v ∈ Set.Ioo a b,
      HasDerivAt (f u) (rhs u v) v := by
    intro v hv
    have hSliceNhds : D.vSlice u ∈ 𝓝 v :=
      Filter.mem_of_superset (Ioo_mem_nhds hv.1 hv.2) fun x hx =>
        hSlice ⟨hx.1.le, hx.2.le⟩
    have hWithin := hLaw (u, v) (hSegment v ⟨hv.1.le, hv.2.le⟩)
    exact hWithin.hasDerivAt hSliceNhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hf hDerivative hIntegrable
  exact hFTC.symm

end ExtensionPrinciple.Proofs
