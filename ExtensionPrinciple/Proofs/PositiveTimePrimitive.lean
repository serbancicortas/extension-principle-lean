import ExtensionPrinciple.Proofs.BoundaryTimeC2

/-! P07 earlier-label primitive calculus, sole source TeX824–850.
A concrete integral of an internally constructed C1 positive density supplies
C2 time. This generic calculus lemma does not supply any solution estimate. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Topology
open scoped ContDiff

/-- Literal time primitive with prescribed base value. -/
def densityTimePrimitive (a t0 : ℝ) (d : ℝ → ℝ) (x : ℝ) : ℝ :=
  t0 + ∫ s in a..x, d s

/-- A C1 density on the earlier half-line has an endpoint-inclusive C2 primitive. -/
theorem densityTimePrimitive_calculus {a b t0 : ℝ} {d : ℝ → ℝ}
    (hab : a ≤ b) (hd : ContDiffOn ℝ 1 d (Set.Iic b)) :
    (∀ x ∈ Set.Iic b, HasDerivWithinAt (densityTimePrimitive a t0 d)
      (d x) (Set.Iic b) x) ∧
    ContDiffOn ℝ 2 (densityTimePrimitive a t0 d) (Set.Iic b) := by
  have hDerivative : ∀ x ∈ Set.Iic b,
      HasDerivWithinAt (densityTimePrimitive a t0 d) (d x) (Set.Iic b) x := by
    intro x hx
    have hSegment : Set.uIcc a x ⊆ Set.Iic b := by
      intro s hs
      exact hs.2.trans (max_le hab hx)
    have hInt : IntervalIntegrable d volume a x :=
      (hd.continuousOn.mono hSegment).intervalIntegrable
    have hLocalCont : ContinuousOn d (Set.Icc (x-1) b) :=
      hd.continuousOn.mono Set.Icc_subset_Iic_self
    have hxLocal : x ∈ Set.Icc (x-1) b := ⟨by linarith, hx⟩
    letI : Fact (x ∈ Set.Icc (x-1) b) := ⟨hxLocal⟩
    have hMeas : StronglyMeasurableAtFilter d (𝓝[Set.Icc (x-1) b] x) volume :=
      hLocalCont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hFTC := intervalIntegral.integral_hasDerivWithinAt_right hInt
      (s := Set.Icc (x-1) b) (t := Set.Icc (x-1) b) hMeas (hLocalCont x hxLocal)
    have hLocal : Set.Icc (x-1) b ∈ 𝓝[Set.Iic b] x := by
      have hLower : Set.Ici (x-1) ∈ 𝓝 x := Ici_mem_nhds (by linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hLower, self_mem_nhdsWithin] with y hy hyb
      exact ⟨hy,hyb⟩
    exact (hFTC.mono_of_mem_nhdsWithin hLocal).const_add t0

  refine ⟨hDerivative,?_⟩
  have hidx : (1 : ℕ∞ω)+1 = 2 := by norm_num
  rw [←hidx, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1)
    (uniqueDiffOn_Iic b)]
  refine ⟨?_, ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ (d x), ?_, ?_⟩⟩
  · intro h
    norm_num at h
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff.comp_contDiffOn hd
  · intro x hx
    exact (hDerivative x hx).hasFDerivWithinAt

end ExtensionPrinciple.Proofs
