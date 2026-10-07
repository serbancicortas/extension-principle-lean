import ExtensionPrinciple.Proofs.ScalarRatioLogVariation
import ExtensionPrinciple.Proofs.CubicInterpolationSegment
import ExtensionPrinciple.Proofs.CubicInterpolationMass
import ExtensionPrinciple.Internal.RadialInterpolation

/-! Exact P06 consumer, latest TeX711–786. BV(5.2) remains an explicit
input; all transport, segment, mass and axis estimates are internal. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The paper's cubic interpolation estimate on the whole original triangle. -/
theorem source_scalarRatio_cubic_bound {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ (originalTriangle ui).points,
      |scalarRatio F p.1 p.2|^3 ≤ C * mu F p.1 p.2 := by
  have hSource := hData.2.1
  have hκ := hGeometry.2.2.1
  obtain ⟨C0,hC0,hUniform,hVariation⟩ :=
    source_scalarRatio_log_variation_bound hData hBV52 hGeometry hScalar
  have hC0pos : 0 < C0 := by linarith only [hC0]
  have hCubicPos : 0 < 32*C0/κ :=
    div_pos (mul_pos (by norm_num : (0 : ℝ) < 32) hC0pos) hκ
  refine ⟨32*C0/κ,hCubicPos,?_⟩
  intro p hp
  by_cases hAxis : p.1 = p.2
  · have hAxisPoint : (p.1,p.1) ∈ (originalTriangle ui).points := by
      have hp' : (p.1,p.2) ∈ (originalTriangle ui).points := hp
      rw [← hAxis] at hp'
      exact hp'
    have hTheta := (hSource.2.1.2.2.2.1 p.1 hAxisPoint).2.2.1
    simp only [scalarRatio,← hAxis,hTheta,zero_div,abs_zero,mu]
    norm_num
  · have hOff : p ∈ (originalTriangle ui).offAxis :=
      ⟨hp,lt_of_le_of_ne ((originalTriangle_mem_iff ui p).mp hp).2.1 hAxis⟩
    have hR := hSource.2.1.2.2.2.2 p hOff
    have hMu := (hSource.2.2.1 p hp).2.2.1
    by_cases hZero : |scalarRatio F p.1 p.2| = 0
    · rw [hZero]
      simpa only [zero_pow (by decide : 3 ≠ 0)] using mul_nonneg hCubicPos.le hMu
    · have hA : 0 < |scalarRatio F p.1 p.2| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hZero)
      have hT : ∀ q ∈ (originalTriangle ui).offAxis,
          |scalarRatio F q.1 q.2| ≤ C0 := by
        intro q hq
        have h := hUniform q hq
        linarith only [h,abs_nonneg (F.r q.1 q.2 *
          radialDerivative (originalTriangle ui) F (scalarRatio F) q.1 q.2)]
      obtain ⟨hd,v0,huv0,hv0v,hLevel,hSegment⟩ :=
        source_cubicInterpolation_segment hSource hC0 hT hVariation hOff hA
      have hV0 := (hSegment v0 ⟨le_rfl,hv0v.le⟩).1
      have hMass := source_cubicInterpolation_mass_lower_bound hSource hκ hA.le
        hV0 hOff hv0v.le
        (fun v hv => (hGeometry.2.2.2.1 (p.1,v) (hSegment v hv).1.1).2.2.1)
        (fun v hv => (hSegment v hv).2.2.2)
      rw [hLevel] at hMass
      have hPositiveFactor : 0 ≤ 64*C0/(κ*F.r p.1 p.2) :=
        (div_pos (mul_pos (by norm_num) hC0pos) (mul_pos hκ hR)).le
      have hScaled := mul_le_mul_of_nonneg_right hMass hPositiveFactor
      have hLeft :
          (κ*|scalarRatio F p.1 p.2|^2/8 *
            (F.r p.1 p.2-(F.r p.1 p.2-
              F.r p.1 p.2*|scalarRatio F p.1 p.2|/(8*C0)))) *
            (64*C0/(κ*F.r p.1 p.2)) = |scalarRatio F p.1 p.2|^3 := by
        field_simp [ne_of_gt hκ,ne_of_gt hC0pos,ne_of_gt hR]
        ring
      have hRight : F.m p.1 p.2*(64*C0/(κ*F.r p.1 p.2)) =
          (32*C0/κ)*mu F p.1 p.2 := by
        rw [mu_eq_mass_ratio_on_domain hSource hp]
        field_simp [ne_of_gt hκ,ne_of_gt hR]
        ring
      rw [hLeft,hRight] at hScaled
      exact hScaled

/-- Exact frozen P06 proposition, with a single shared conclusion constant. -/
theorem radialDerivativeAndInterpolation_proved (ui : ℝ) (F : NullFields) :
    Internal.radialDerivativeAndInterpolation ui F := by
  intro hData B _hB _hBlueshift hBV52 hP03 hP05
  obtain ⟨ℓ,Λ,κ,hGeometry⟩ := hP03
  obtain ⟨P,hP,hWeighted⟩ :=
    source_weightedAlphaDerivative_uniform_bound hData hBV52 hGeometry.1 hP05
  obtain ⟨C,hC,hCubic⟩ :=
    source_scalarRatio_cubic_bound hData hBV52 hGeometry.1 hP05
  refine ⟨P+C,add_pos hP hC,?_⟩
  intro p hp
  constructor
  · by_cases hAxis : p.1 = p.2
    · have hAxisPoint : (p.1,p.1) ∈ (originalTriangle ui).points := by
        have hp' : (p.1,p.2) ∈ (originalTriangle ui).points := hp
        rw [← hAxis] at hp'
        exact hp'
      have hRadius := (hData.2.1.2.1.2.2.2.1 p.1 hAxisPoint).1
      rw [weightedAlphaDerivative,← hAxis,hRadius,zero_mul,abs_zero]
      exact (add_pos hP hC).le
    · have hOff : p ∈ (originalTriangle ui).offAxis :=
        ⟨hp,lt_of_le_of_ne ((originalTriangle_mem_iff ui p).mp hp).2.1 hAxis⟩
      exact (hWeighted p hOff).trans (by linarith only [hC])
  · have hMu := (hData.2.1.2.2.1 p hp).2.2.1
    exact (hCubic p hp).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hP] : C ≤ P+C) hMu)

end ExtensionPrinciple.Proofs
