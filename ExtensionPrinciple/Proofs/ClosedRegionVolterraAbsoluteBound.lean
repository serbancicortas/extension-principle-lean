import ExtensionPrinciple.Proofs.ClosedRegionVolterraOrder
import ExtensionPrinciple.Proofs.ClosedRegionVolterraLinearity

/-! Absolute domination for the remainder forcing at latest TeX1333–1340.
Generic test bounds must be internally discharged by source estimates. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem closedRegion_sidewaysVolterraOperator_abs_bound
    {S : Set Point} (hClosed : IsClosed S) {V f g : Point → ℝ} {N s t : ℝ}
    (hV : ContinuousOn V S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hts : t ≤ s)
    (hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S)
    (hKernel : ∀ p ∈ S, 0 ≤ V p)
    (hBound : ∀ p ∈ S, |f p| ≤ N*g p) :
    |sidewaysVolterraOperator V f s t| ≤ N*sidewaysVolterraOperator V g s t := by
  have hUpper := closedRegion_sidewaysVolterraOperator_mono hClosed hV hf
    ((continuousOn_const (c := N)).mul hg) hts hPoints hKernel
    (fun p hp => (abs_le.mp (hBound p hp)).2)
  have hLower := closedRegion_sidewaysVolterraOperator_mono hClosed hV
    ((continuousOn_const (c := -N)).mul hg) hf hts hPoints hKernel (by
      intro p hp
      change (-N)*g p ≤ f p
      simpa only [neg_mul] using (abs_le.mp (hBound p hp)).1)
  change sidewaysVolterraOperator V f s t ≤
    sidewaysVolterraOperator V (fun p => N*g p) s t at hUpper
  change sidewaysVolterraOperator V (fun p => (-N)*g p) s t ≤
    sidewaysVolterraOperator V f s t at hLower
  rw [sidewaysVolterraOperator_const_mul N s t] at hUpper
  rw [sidewaysVolterraOperator_const_mul (-N) s t] at hLower
  exact abs_le.mpr ⟨by simpa only [neg_mul] using hLower,hUpper⟩

end ExtensionPrinciple.Proofs
