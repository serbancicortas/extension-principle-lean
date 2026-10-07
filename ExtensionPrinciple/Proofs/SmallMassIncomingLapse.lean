import ExtensionPrinciple.Proofs.SmallMassIncomingWeightDerivative
import ExtensionPrinciple.Proofs.SmallObservationInteriorMass
import ExtensionPrinciple.Proofs.GenericLambdaMonotonicity

/-! Weak incoming-rate comparison on actual entered radius-cylinder rays,
latest TeX1249–1258. Entry is an actual boundary point, and P12 supplies the
mass envelope everywhere on the certified incoming segment. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_incomingLapse_bound
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    {a u : ℝ} (ha : a ∈ Set.Icc C.a0 C.a1) (hu : u ∈ Set.Icc a C.a1)
    (hOff : u < C.boundary a)
    (hGap : 2*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) < F.r u (C.boundary a)) :
    1-2*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/F.r u (C.boundary a) ≤
      F.lambda u (C.boundary a)/F.lambda a (C.boundary a) ∧
    F.lambda u (C.boundary a)/F.lambda a (C.boundary a) ≤ 1 := by
  let v := C.boundary a
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let J := Set.Icc a u
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hEntry := hC.2.2 a ha
  have hCoords := (originalTriangle_offAxis_mem_iff ui (a,v)).mp hEntry.1
  have huNeg : u < 0 := hOff.trans_le hCoords.2.2
  have hRadiusAnti := source_radius_incoming_strictAntiOn_domain hSource
    hCoords.1 hu.1 hOff.le hCoords.2.2 huNeg
  have hPoints : ∀ x ∈ J, (x,v) ∈ (originalTriangle ui).offAxis := by
    intro x hx
    exact (originalTriangle_offAxis_mem_iff ui (x,v)).mpr
      ⟨hCoords.1.trans hx.1,hx.2.trans_lt hOff,hCoords.2.2⟩
  have hCylinder : ∀ x ∈ J, (x,v) ∈ Internal.cylinderPoints (originalTriangle ui) F C := by
    intro x hx
    refine ⟨(hPoints x hx).1,⟨ha.1.trans hx.1,hx.2.trans hu.2⟩,?_⟩
    have h := hRadiusAnti.antitoneOn ⟨le_rfl,hu.1⟩ hx hx.1
    rw [hEntry.2] at h
    exact h
  have hGaps : ∀ x ∈ J, 2*M < F.r x v := by
    intro x hx
    exact hGap.trans_le (hRadiusAnti.antitoneOn hx ⟨hu.1,le_rfl⟩ hx.2)
  let g := fun x => F.lambda x v*F.r x v/(F.r x v-2*M)
  have hLambda : ContinuousOn (fun x => F.lambda x v) J :=
    hSource.1.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => (hPoints x hx).1)
  have hRadius : ContinuousOn (fun x => F.r x v) J :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => (hPoints x hx).1)
  have hCont : ContinuousOn g J :=
    (hLambda.mul hRadius).div (hRadius.sub continuousOn_const)
      (fun x hx => ne_of_gt (sub_pos.mpr (hGaps x hx)))
  let slope := fun x => F.lambda x v*F.nu x v*(mu F x v*F.r x v-2*M)/
    ((1-mu F x v)*(F.r x v-2*M)^2)
  have hDerivative : ∀ x ∈ interior J, HasDerivWithinAt g (slope x) (interior J) x := by
    intro x hx
    have hxJ := interior_subset hx
    have h := source_collarIncomingLapse_weight_hasDerivWithinAt hSource (hPoints x hxJ) (hGaps x hxJ)
    exact h.mono (fun y hy => (hPoints y (interior_subset hy)).1)
  have hSlope : ∀ x ∈ interior J, 0 ≤ slope x := by
    intro x hx
    have hxJ := interior_subset hx
    have hp := hPoints x hxJ
    have hSigns := hSource.2.2.1 (x,v) hp.1
    have hR := hSource.2.1.2.2.2.2 (x,v) hp
    have hm := source_radiusCylinder_small_observation_interior_mass_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation (x,v) (hCylinder x hxJ)
    have hIdentity : mu F x v*F.r x v = 2*F.m x v := by
      rw [mu_eq_mass_ratio_on hSource hp.1]
      exact div_mul_cancel₀ _ hR.ne'
    have hMassCoefficient : mu F x v*F.r x v-2*M ≤ 0 := by
      rw [hIdentity]
      nlinarith only [hm.2]
    exact div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hSigns.1.le hSigns.2.1.le)
        hMassCoefficient)
      (mul_nonneg (sub_pos.mpr hSigns.2.2.2).le (sq_nonneg _))
  have hMono : MonotoneOn g J :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a u) hCont hDerivative hSlope
  have hCompare := hMono ⟨le_rfl,hu.1⟩ ⟨hu.1,le_rfl⟩ hu.1
  have hEntryPos := (hSource.2.2.1 (a,v) hEntry.1.1).1
  have hEndPos := hSource.2.1.2.2.2.2 (u,v) (hPoints u ⟨hu.1,le_rfl⟩)
  have hEntryGap := sub_pos.mpr (hGaps a ⟨le_rfl,hu.1⟩)
  have hEntryWeight : F.lambda a v ≤ g a := by
    apply (le_div_iff₀ hEntryGap).2
    change F.lambda a v*(F.r a v-2*M) ≤ F.lambda a v*F.r a v
    nlinarith only [mul_nonneg hEntryPos.le (mul_nonneg (by norm_num : (0:ℝ)≤2) hM.le)]
  have hWeight : F.lambda a v ≤ g u := hEntryWeight.trans hCompare
  have hCross := (le_div_iff₀ (sub_pos.mpr hGap)).1 hWeight
  have hLower : 1-2*M/F.r u v ≤ F.lambda u v/F.lambda a v := by
    have hRearrange : (F.r u v-2*M)*F.lambda a v ≤ F.lambda u v*F.r u v := by
      simpa only [g,mul_comm] using hCross
    calc
      1-2*M/F.r u v = (F.r u v-2*M)/F.r u v := by field_simp [hEndPos.ne']
      _ ≤ F.lambda u v/F.lambda a v :=
        (div_le_div_iff₀ hEndPos hEntryPos).2 hRearrange
  have hLambdaAnti := source_lambda_incoming_antitoneOn_domain hSource
    hCoords.1 hu.1 hOff.le hCoords.2.2 huNeg
  have hUpper : F.lambda u v/F.lambda a v ≤ 1 := by
    apply (div_le_iff₀ hEntryPos).2
    simpa only [one_mul] using hLambdaAnti ⟨le_rfl,hu.1⟩ ⟨hu.1,le_rfl⟩ hu.1
  exact ⟨hLower,hUpper⟩

end ExtensionPrinciple.Proofs
