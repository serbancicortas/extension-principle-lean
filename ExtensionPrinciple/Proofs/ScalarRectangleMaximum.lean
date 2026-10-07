import ExtensionPrinciple.Proofs.ScalarRectangleGeometry
import ExtensionPrinciple.Proofs.CompactWidthBootstrap

/-! Certified maximum of theta on actual varying-width rectangles.
Latest TeX 665–677. Compact subtype parameters certify the real supremum,
its continuity, attainment, and domination; no boundary trace is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

abbrev ScalarRectangleParameters (ui u : ℝ) :=
  (Set.Icc ui u) × (Set.Icc (0 : ℝ) 1)

def selectedRectangleMaximum (F : NullFields) (ui u vstar w : ℝ) : ℝ :=
  sSup ((fun p : ScalarRectangleParameters ui u =>
    |F.theta p.1.val (vstar - w * p.2.val)|) '' Set.univ)

/-- The actual rectangle carrier supplies a continuous, attained maximum. -/
theorem selectedRectangleMaximum_certified
    {ui u vstar η ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (hη : 0 ≤ η) (hWidth : Λ * η ≤ F.r u vstar / 2) :
    ContinuousOn (selectedRectangleMaximum F ui u vstar) (Set.Icc 0 η) ∧
      ∀ w ∈ Set.Icc 0 η, ∃ s ∈ Set.Icc ui u, ∃ σ ∈ Set.Icc (0 : ℝ) 1,
        selectedRectangleMaximum F ui u vstar w = |F.theta s (vstar-w*σ)| ∧
          ∀ t ∈ Set.Icc ui u, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            |F.theta t (vstar-w*τ)| ≤ selectedRectangleMaximum F ui u vstar w := by
  let W := Set.Icc (0 : ℝ) η
  let P := ScalarRectangleParameters ui u
  let g : W → P → ℝ := fun w p => |F.theta p.1.val (vstar-w.val*p.2.val)|
  have hRect := selectedRectangle_offAxis_geometry hSource hG hui huvstar hvstar hη hWidth
  have hParam : Continuous (fun p : W × P =>
      (p.2.1.val, vstar-p.1.val*p.2.2.val)) := by
    dsimp [P, ScalarRectangleParameters, W]
    fun_prop
  have hPoints : ∀ p : W × P,
      (p.2.1.val, vstar-p.1.val*p.2.2.val) ∈ (originalTriangle ui).points := by
    intro p
    have hProductNonneg : 0 ≤ p.1.val*p.2.2.val :=
      mul_nonneg p.1.property.1 p.2.2.property.1
    have hProductUpper : p.1.val*p.2.2.val ≤ η := by
      calc
        p.1.val*p.2.2.val ≤ p.1.val*1 :=
          mul_le_mul_of_nonneg_left p.2.2.property.2 p.1.property.1
        _ ≤ η := by simpa only [mul_one] using p.1.property.2
    exact (hRect.2 _ p.2.1.property _
      ⟨by linarith, by linarith⟩).1.1
  have hTheta := hSource.1.2.2.2.1.continuousOn.comp_continuous hParam hPoints
  have hJoint : Continuous (fun p : W × P => g p.1 p.2) := hTheta.abs
  have hSup : Continuous (fun w : W => sSup (g w '' Set.univ)) :=
    continuous_compact_parameter_maximum isCompact_univ hJoint
  have hMaxCont : ContinuousOn (selectedRectangleMaximum F ui u vstar) W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hSup
  refine ⟨hMaxCont, ?_⟩
  intro w hw
  have hSlice : Continuous (g ⟨w,hw⟩) := hJoint.comp (continuous_const.prodMk continuous_id)
  have hNonempty : (Set.univ : Set P).Nonempty :=
    ⟨(⟨ui,⟨le_rfl,hui⟩⟩,⟨0,⟨le_rfl,by norm_num⟩⟩),Set.mem_univ _⟩
  obtain ⟨p, hp, hEq, hUpper⟩ := isCompact_univ.exists_sSup_image_eq_and_ge hNonempty hSlice.continuousOn
  refine ⟨p.1.val,p.1.property,p.2.val,p.2.property,hEq,?_⟩
  intro t ht τ hτ
  have h := hUpper (⟨t,ht⟩,⟨τ,hτ⟩) (Set.mem_univ _)
  change |F.theta t (vstar-w*τ)| ≤ |F.theta p.1.val (vstar-w*p.2.val)| at h
  change |F.theta t (vstar-w*τ)| ≤ sSup (g ⟨w,hw⟩ '' Set.univ)
  rw [hEq]
  exact h

private theorem exists_unitParameter_transverse
    {vstar w y : ℝ} (hw : 0 ≤ w) (hy : y ∈ Set.Icc (vstar-w) vstar) :
    ∃ σ ∈ Set.Icc (0 : ℝ) 1, y = vstar-w*σ := by
  by_cases hwZero : w = 0
  · refine ⟨0,⟨le_rfl,by norm_num⟩,?_⟩
    subst w
    simp only [sub_zero] at hy
    have hEq : y = vstar := le_antisymm hy.2 hy.1
    simpa only [zero_mul,sub_zero] using hEq
  · have hwPos : 0 < w := lt_of_le_of_ne hw (Ne.symm hwZero)
    refine ⟨(vstar-y)/w,⟨div_nonneg (sub_nonneg.mpr hy.2) hw,
      (div_le_one hwPos).mpr (by linarith [hy.1])⟩,?_⟩
    field_simp [hwZero]
    <;> ring

/-- Parameter domination transfers to every actual point of the closed rectangle. -/
theorem selectedRectangleMaximum_dominates
    {ui u vstar w ℓ Λ κ : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hG : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hui : ui ≤ u) (huvstar : u < vstar) (hvstar : vstar ≤ 0)
    (hw : 0 ≤ w) (hWidth : Λ*w ≤ F.r u vstar/2) :
    ∀ s ∈ Set.Icc ui u, ∀ y ∈ Set.Icc (vstar-w) vstar,
      |F.theta s y| ≤ selectedRectangleMaximum F ui u vstar w := by
  have hCert := selectedRectangleMaximum_certified hSource hG hui huvstar hvstar hw hWidth
  obtain ⟨t,ht,σ,hσ,hEq,hUpper⟩ := hCert.2 w ⟨hw,le_rfl⟩
  intro s hs y hy
  obtain ⟨τ,hτ,hParam⟩ := exists_unitParameter_transverse hw hy
  rw [hParam]
  exact hUpper s hs τ hτ

end ExtensionPrinciple.Proofs
