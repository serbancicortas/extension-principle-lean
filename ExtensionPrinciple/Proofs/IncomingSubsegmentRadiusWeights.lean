import ExtensionPrinciple.Proofs.IncomingRadiusWeights

/-! Exact inverse-radius-square calculus on an arbitrary actual incoming
subsegment, source TeX 1774–1777.  Regularity, positivity, and integrability
are derived from SourceSolution on the represented segment. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

/-- The original-coordinate incoming weight is continuous on every compact
ray subsegment lying strictly before its terminal label. -/
theorem source_incoming_subsegment_inverse_square_continuousOn
    {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (huiA : ui ≤ a) (_hab : a ≤ b) (hbv : b < v) (hv0 : v ≤ 0) :
    ContinuousOn (fun s => -F.nu s v / F.r s v ^ 2) (Set.Icc a b) := by
  let Q := originalTriangle ui
  have hPoints : ∀ s ∈ Set.Icc a b, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨huiA.trans hs.1, hs.2.trans hbv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 hbv) hv0, hv0⟩
  have hOff : ∀ s ∈ Set.Icc a b, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact ⟨hPoints s hs, lt_of_le_of_lt hs.2 hbv⟩
  have hR : ContinuousOn (fun s => F.r s v) (Set.Icc a b) :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hNu : ContinuousOn (fun s => F.nu s v) (Set.Icc a b) :=
    hSource.1.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hNonzero : ∀ s ∈ Set.Icc a b, F.r s v ≠ 0 := by
    intro s hs
    exact ne_of_gt (hSource.2.1.2.2.2.2 (s, v) (hOff s hs))
  exact hNu.neg.div (hR.pow 2) (fun s hs => pow_ne_zero 2 (hNonzero s hs))

/-- Exact inverse-square primitive on any actual incoming subsegment,
including a segment with endpoint `v = 0`. -/
theorem source_incoming_subsegment_inverse_square_integral
    {ui a b v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (huiA : ui ≤ a) (hab : a ≤ b) (hbv : b < v) (hv0 : v ≤ 0) :
    (∫ s in a..b, -F.nu s v / F.r s v ^ 2) =
      (F.r b v)⁻¹ - (F.r a v)⁻¹ := by
  let Q := originalTriangle ui
  have hPoints : ∀ s ∈ Set.Icc a b, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨huiA.trans hs.1, hs.2.trans hbv.le,
        lt_of_lt_of_le (lt_of_le_of_lt hs.2 hbv) hv0, hv0⟩
  have hOff : ∀ s ∈ Set.Icc a b, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact ⟨hPoints s hs, lt_of_le_of_lt hs.2 hbv⟩
  have hR : ContinuousOn (fun s => F.r s v) (Set.Icc a b) :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hNonzero : ∀ s ∈ Set.Icc a b, F.r s v ≠ 0 := by
    intro s hs
    exact ne_of_gt (hSource.2.1.2.2.2.2 (s, v) (hOff s hs))
  have hIntegrand : ContinuousOn (fun s => -F.nu s v / F.r s v ^ 2)
      (Set.Icc a b) :=
    source_incoming_subsegment_inverse_square_continuousOn
      hSource huiA hab hbv hv0
  have hPrimitive : ContinuousOn (fun s => (F.r s v)⁻¹) (Set.Icc a b) :=
    hR.inv₀ hNonzero
  have hDerivative : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun s => (F.r s v)⁻¹) (-F.nu s v / F.r s v ^ 2) s := by
    intro s hs
    have hp := hOff s ⟨hs.1.le, hs.2.le⟩
    have hr := hSource.2.1.2.2.2.2 (s, v) hp
    have hNhds : Q.uSlice v ∈ 𝓝 s :=
      Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
        (fun t ht => hPoints t ⟨ht.1.le, ht.2.le⟩)
    have hd := (hSource.2.2.2.1 (s, v) hp.1).inv (ne_of_gt hr)
    exact hd.hasDerivAt hNhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hPrimitive hDerivative (hIntegrand.intervalIntegrable_of_Icc hab)
  exact hFTC

end ExtensionPrinciple.Proofs
