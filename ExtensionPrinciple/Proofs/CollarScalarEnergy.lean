import ExtensionPrinciple.Proofs.CollarWeightedCauchySchwarz
import ExtensionPrinciple.Proofs.CollarRadialIntegrals
import ExtensionPrinciple.Proofs.CollarMarginComparison

/-! Internal collar scalar energy comparison, latest TeX 1006–1012.
The local off-axis point is on the actual radius cylinder. All weights,
regularity and mass/radius integrals are produced from the source solution. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Weighted Cauchy–Schwarz controls the normalized scalar trace difference
by the actual annular mass deficit and inverse-radius difference. -/
theorem source_radiusCylinder_scalar_difference_sq_bound
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hpOff : p ∈ (originalTriangle ui).offAxis) :
    (F.zeta p.1 (C.boundary p.1) / (-F.nu p.1 (C.boundary p.1)) -
      F.zeta p.1 p.2 / (-F.nu p.1 (C.boundary p.1)))^2 ≤
      (2*(F.m p.1 (C.boundary p.1)-F.m p.1 p.2) /
        (1-mu F p.1 (C.boundary p.1))) *
        ((F.r p.1 p.2)⁻¹-C.radius⁻¹) := by
  rcases p with ⟨u,v⟩
  rcases (originalTriangle_offAxis_mem_iff ui (u,v)).mp hpOff with ⟨hui,huv,hv0⟩
  have hu0 : u < 0 := huv.trans_le hv0
  have huC := hp.2.1
  have hBoundary := hC.2.2 u huC
  have hBoundary0 := ((originalTriangle_offAxis_mem_iff ui (u,C.boundary u)).mp hBoundary.1).2.2
  have hvBoundary := (radiusCylinder_point_label_bounds hSource hC hp).2.1
  let I := Set.Icc v (C.boundary u)
  have hIcc : I ⊆ Set.Icc u 0 := Set.Icc_subset_Icc huv.le hBoundary0
  have hOff : ∀ x ∈ I, (u,x) ∈ (originalTriangle ui).offAxis := by
    intro x hx
    exact (originalTriangle_offAxis_mem_iff ui (u,x)).mpr
      ⟨hui,huv.trans_le hx.1,hx.2.trans hBoundary0⟩
  have hPoints : ∀ x ∈ I, (u,x) ∈ (originalTriangle ui).points :=
    fun x hx => (hOff x hx).1
  have hCyl : ∀ x ∈ I,
      (u,x) ∈ Internal.cylinderPoints (originalTriangle ui) F C := by
    intro x hx
    have hR := (radius_outgoing_strictMonoOn hSource hui hu0).monotoneOn
      (hIcc hx) ⟨hBoundary.1.2.le,hBoundary0⟩ hx.2
    rw [hBoundary.2] at hR
    exact ⟨hPoints x hx,huC,hR⟩
  have hR := (source_radius_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hLambda := (source_lambda_continuousOn_vSegment hSource hui hu0).mono hIcc
  have hSlice : I ⊆ (originalTriangle ui).vSlice u := hPoints
  have hNu := ((C1On_vSlice hSource.1.2.1 u).continuousOn).mono hSlice
  have hMu : ContinuousOn (fun x => mu F u x) I :=
    hSource.2.1.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hPoints
  have hT : ContinuousOn (scalarRatio F u) I :=
    (source_ratios_C1On hSource).1.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hPoints
  have hMargin : ∀ x ∈ I, 0 < 1-mu F u x :=
    fun x hx => sub_pos.mpr (hSource.2.2.1 (u,x) (hPoints x hx)).2.2.2
  have hRpos : ∀ x ∈ I, 0 < F.r u x :=
    fun x hx => hSource.2.1.2.2.2.2 (u,x) (hOff x hx)
  let rho : ℝ → ℝ := fun x => F.nu u x / F.nu u (C.boundary u)
  let w : ℝ → ℝ := fun x => (1-mu F u x)*F.lambda u x
  let g : ℝ → ℝ := fun x => rho x / ((1-mu F u x)*F.r u x)
  have hRho : ContinuousOn rho I := hNu.div_const _
  have hMarginC : ContinuousOn (fun x => 1-mu F u x) I :=
    (continuousOn_const (c := (1:ℝ))).sub hMu
  have hw : ContinuousOn w I := hMarginC.mul hLambda
  have hg : ContinuousOn g I := hRho.div (hMarginC.mul hR)
    (fun x hx => ne_of_gt (mul_pos (hMargin x hx) (hRpos x hx)))
  have hwNonneg : ∀ x ∈ I, 0 ≤ w x := by
    intro x hx
    exact mul_nonneg (hMargin x hx).le
      (hSource.2.2.1 (u,x) (hPoints x hx)).1.le
  have hCS := collar_weighted_integral_mul_sq_le hvBoundary hw hT hg hwNonneg
  have hProduct : (∫ x in v..C.boundary u, w x*scalarRatio F u x*g x) =
      ∫ x in v..C.boundary u,
        F.lambda u x*rho x*scalarRatio F u x/F.r u x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ I := by simpa only [Set.uIcc_of_le hvBoundary] using hx
    dsimp [w,g]
    field_simp [ne_of_gt (hMargin x hxI),ne_of_gt (hRpos x hxI)]
  have hIntegrals := source_collar_radial_integrals hSource hpOff hBoundary.1 hvBoundary
  have hEnergy : (∫ x in v..C.boundary u, w x*(scalarRatio F u x)^2) =
      2*(F.m u (C.boundary u)-F.m u v) := hIntegrals.2
  have hWeightPoint : ∀ x ∈ I,
      w x*(g x)^2 ≤ (1/(1-mu F u (C.boundary u)))*
        (F.lambda u x/(F.r u x)^2) := by
    intro x hx
    have hBound := source_radiusCylinder_normalizedLapse_margin_bound
      hSource hC (hCyl x hx)
    simp only [neg_div_neg_eq] at hBound
    have hIdentity : w x*(g x)^2 =
        (F.lambda u x/(F.r u x)^2)*(rho x)^2/(1-mu F u x) := by
      dsimp [w,g]
      field_simp [ne_of_gt (hMargin x hx),ne_of_gt (hRpos x hx)]
    rw [hIdentity]
    have hMultiplier : 0 ≤ F.lambda u x/(F.r u x)^2 :=
      div_nonneg (hSource.2.2.1 (u,x) (hPoints x hx)).1.le (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_left hBound hMultiplier
    dsimp [rho]
    calc
      _ = (F.lambda u x/(F.r u x)^2)*
          ((F.nu u x/F.nu u (C.boundary u))^2/(1-mu F u x)) := by ring
      _ ≤ (F.lambda u x/(F.r u x)^2)*(1/(1-mu F u (C.boundary u))) := h
      _ = _ := by ring
  have hWeightC : ContinuousOn (fun x => w x*(g x)^2) I := hw.mul (hg.pow 2)
  have hModelC : ContinuousOn
      (fun x => (1/(1-mu F u (C.boundary u)))*(F.lambda u x/(F.r u x)^2)) I :=
    continuousOn_const.mul (hLambda.div (hR.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (hRpos x hx))))
  have hWeightIntegral := intervalIntegral.integral_mono_on hvBoundary
    (hWeightC.intervalIntegrable_of_Icc (μ := volume) hvBoundary)
    (hModelC.intervalIntegrable_of_Icc (μ := volume) hvBoundary) hWeightPoint
  rw [intervalIntegral.integral_const_mul,hIntegrals.1,hBoundary.2] at hWeightIntegral
  have hEnergyNonneg : 0 ≤ 2*(F.m u (C.boundary u)-F.m u v) := by
    rw [← hEnergy]
    exact intervalIntegral.integral_nonneg hvBoundary
      (fun x hx => mul_nonneg (hwNonneg x hx) (sq_nonneg _))
  rw [hProduct,hEnergy] at hCS
  have hTransport := source_normalizedZeta_integral hSource hpOff hBoundary.1
    hvBoundary hBoundary.1.1
  change F.zeta u (C.boundary u)/(-F.nu u (C.boundary u)) -
      F.zeta u v/(-F.nu u (C.boundary u)) =
      ∫ x in v..C.boundary u, F.lambda u x*rho x*scalarRatio F u x/F.r u x
    at hTransport
  rw [← hTransport] at hCS
  calc
    _ ≤ 2*(F.m u (C.boundary u)-F.m u v)*
        (∫ x in v..C.boundary u, w x*(g x)^2) := hCS
    _ ≤ 2*(F.m u (C.boundary u)-F.m u v)*
        ((1/(1-mu F u (C.boundary u)))*((F.r u v)⁻¹-C.radius⁻¹)) :=
      mul_le_mul_of_nonneg_left hWeightIntegral hEnergyNonneg
    _ = _ := by ring

end ExtensionPrinciple.Proofs
