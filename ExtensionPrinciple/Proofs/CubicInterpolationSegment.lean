import ExtensionPrinciple.Proofs.CubicInterpolationWindow
import ExtensionPrinciple.Proofs.RadialSubsegment

/-! Actual outgoing subsegment in latest TeX765–780. The conditional scalar
and variation bounds are supplied by P06's proved transport packet; they are
not additional hypotheses of its frozen proposition. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The source radius window is realized on the same actual cone, and the
scalar ratio stays above half its terminal magnitude throughout it. -/
theorem source_cubicInterpolation_segment {ui C0 : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC0 : 1 ≤ C0)
    (hUniform : ∀ q ∈ (originalTriangle ui).offAxis,
      |scalarRatio F q.1 q.2| ≤ C0)
    (hVariation : ∀ u a b, (u,a) ∈ (originalTriangle ui).offAxis →
      (u,b) ∈ (originalTriangle ui).offAxis → a ≤ b →
      |scalarRatio F u b - scalarRatio F u a| ≤
        C0 * Real.log (F.r u b / F.r u a))
    {p : Point} (hp : p ∈ (originalTriangle ui).offAxis)
    (hA : 0 < |scalarRatio F p.1 p.2|) :
    let d := F.r p.1 p.2 * |scalarRatio F p.1 p.2| / (8*C0)
    0 < d ∧ ∃ v0, p.1 < v0 ∧ v0 < p.2 ∧
      F.r p.1 v0 = F.r p.1 p.2-d ∧
      ∀ v ∈ Set.Icc v0 p.2,
        (p.1,v) ∈ (originalTriangle ui).offAxis ∧
        F.r p.1 p.2-d ≤ F.r p.1 v ∧
        F.r p.1 v ≤ F.r p.1 p.2 ∧
        |scalarRatio F p.1 p.2|/2 ≤ |scalarRatio F p.1 v| := by
  let R := F.r p.1 p.2
  let A := |scalarRatio F p.1 p.2|
  let d := R*A/(8*C0)
  have hR : 0 < R := hSource.2.1.2.2.2.2 p hp
  have hC : 0 < C0 := by linarith only [hC0]
  obtain ⟨hd,hSmall,hLeft,hWindow⟩ :=
    cubicInterpolation_radius_window hR hA hC (hUniform p hp)
  obtain ⟨v0,huv0,hv0v,hLevel,hSegment⟩ :=
    source_positive_radial_subsegment hSource hp hLeft (by linarith only [hd])
  refine ⟨hd,v0,huv0,hv0v,hLevel,?_⟩
  intro v hv
  obtain ⟨hOff,hLower,hUpper⟩ := hSegment v hv
  have hOsc := hVariation p.1 v p.2 hOff hp hv.2
  have hLog := hWindow (F.r p.1 v) ⟨hLower,hUpper⟩
  have hDiff : |scalarRatio F p.1 p.2-scalarRatio F p.1 v| ≤ A/2 :=
    hOsc.trans hLog
  have hTriangle : A ≤ |scalarRatio F p.1 p.2-scalarRatio F p.1 v| +
      |scalarRatio F p.1 v| := by
    simpa only [sub_zero] using
      abs_sub_le (scalarRatio F p.1 p.2) (scalarRatio F p.1 v) 0
  exact ⟨hOff,hLower,hUpper,by linarith only [hDiff,hTriangle]⟩

end ExtensionPrinciple.Proofs
