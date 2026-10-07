import ExtensionPrinciple.Proofs.FullEnergyObservation
import ExtensionPrinciple.Proofs.IntrinsicObservationDefect
import ExtensionPrinciple.Proofs.IntrinsicEnergyFluxBalance
import ExtensionPrinciple.Proofs.IntrinsicEnergyWorkIntegralBound
import ExtensionPrinciple.Proofs.IntrinsicEnergySqrtGrowth
import ExtensionPrinciple.Proofs.IntrinsicRecurrenceArithmetic
import ExtensionPrinciple.Proofs.BoundaryVariationValue
import ExtensionPrinciple.Proofs.CylinderSubinterval
import ExtensionPrinciple.Proofs.BoundaryTimeDuration

/-! The original-domain assembly of the intrinsic-energy stabilization
corollary, latest TeX 1589–1661. The recurrence and subinterval square-root
bound use one real value of the actual extended variation. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Set
open scoped ENNReal

private theorem intrinsicVariationValue_unique
    {F : NullFields} {C : Internal.RadiusCylinder}
    {a b V W : ℝ}
    (hV : Internal.IsVariationValue F C a b V)
    (hW : Internal.IsVariationValue F C a b W) : V = W := by
  have hEq : ENNReal.ofReal V = ENNReal.ofReal W := hV.2.symm.trans hW.2
  have hReal := congrArg ENNReal.toReal hEq
  simpa only [ENNReal.toReal_ofReal hV.1, ENNReal.toReal_ofReal hW.1] using hReal

/-- Source-facing intrinsic-energy stabilization on every complete subinterval
of an original-domain radius cylinder. The same actual variation value
controls both the complete-interval recurrence and every subinterval square-
root estimate. -/
theorem source_radiusCylinder_intrinsic_stabilization
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ H q Cwork : ℝ,
      0 < H ∧ 0 < q ∧ q < 1 ∧ 0 < Cwork ∧
      ∀ {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
        (hSource : Internal.SourceSolution (originalTriangle ui) F)
        (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
        (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
        {a b : ℝ} (ha : C.a0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.a1),
        ∃ V : ℝ,
          Internal.IsVariationValue F C a b V ∧
          Real.sqrt (Internal.intrinsicBoundaryEnergy F C b) ≤
            Real.sqrt (Internal.intrinsicBoundaryEnergy F C a) +
              Real.sqrt (C.radius/2)*V ∧
          (Internal.boundaryDuration F C a b = H*C.radius →
            Internal.intrinsicBoundaryEnergy F C b ≤
              q*Internal.intrinsicBoundaryEnergy F C a + Cwork*C.radius*V^2) := by
  obtain ⟨H,δ,hH,hδ,hδle,hObservation⟩ :=
    source_radiusCylinder_full_energy_observation hκ hK
  let q : ℝ := 1-δ/4
  let Cwork : ℝ := 1+H/2+2/δ
  have hqPos : 0 < q := by
    dsimp [q]
    nlinarith only [hδle]
  have hqLt : q < 1 := by
    dsimp [q]
    linarith only [hδ]
  have hCworkPos : 0 < Cwork := by
    dsimp [Cwork]
    positivity
  refine ⟨H,q,Cwork,hH,hqPos,hqLt,hCworkPos,?_⟩
  intro ui F C hSource hC hGeometry a b ha hab hb
  obtain ⟨V,hVariation⟩ :=
    source_radiusCylinder_boundary_variation_has_real_value hSource hC ha hab hb
  obtain ⟨Vsqrt,hVariationSqrt,hSqrt⟩ :=
    source_radiusCylinder_intrinsic_energy_sqrt_variation_bound
      hSource hC ha hab hb
  have hSqrtValue : Vsqrt = V :=
    intrinsicVariationValue_unique hVariationSqrt hVariation
  rw [hSqrtValue] at hSqrt

  refine ⟨V,hVariation,hSqrt,?_⟩
  intro hDuration

  have hApoint : a ∈ Icc C.a0 C.a1 := ⟨ha,hab.trans hb⟩
  have hBpoint : b ∈ Icc C.a0 C.a1 := ⟨ha.trans hab,hb⟩
  have hDurationTime := radiusCylinder_boundaryDuration_eq_time_difference
    hSource hC hApoint hBpoint hab
  have hStrict : a < b := by
    by_contra hNot
    have hEqual : a=b := le_antisymm hab (le_of_not_gt hNot)
    have hZero : Internal.boundaryDuration F C a b = 0 := by
      rw [hDurationTime,hEqual]
      ring
    rw [hZero] at hDuration
    have hPositive : 0 < H*C.radius := mul_pos hH hC.2.1
    linarith

  obtain ⟨C',hA0,hA1,hRadius,hBoundary,hC',hGeometry',hTrace,
      hDurationRestriction,hObservationRestriction,hShiftRestriction,
      hEnergyRestriction,hVariationRestriction⟩ :=
    radiusCylinder_subinterval hC hGeometry ha hStrict hb

  have hDuration' : Internal.boundaryDuration F C' C'.a0 C'.a1 = H*C'.radius := by
    rw [hA0,hA1]
    calc
      Internal.boundaryDuration F C' a b = Internal.boundaryDuration F C a b :=
        hDurationRestriction
      _ = H*C.radius := hDuration
      _ = H*C'.radius := by rw [hRadius]

  let c0 : ℝ := Internal.boundaryTrace C' (alphaRatio F) C'.a0
  obtain ⟨Vobs,hVariationObs,hShiftEnergy,hDefect⟩ :=
    source_radiusCylinder_intrinsic_observation_defect hSource hC'
  have hFullObservation := hObservation hSource hC' hGeometry' hDuration' c0
  have hObservationLower :
      δ*Internal.intrinsicBoundaryEnergy F C' C'.a0 ≤
        Internal.boundaryObservation F C' c0 C'.a0 C'.a1 := by
    rw [← hShiftEnergy]
    exact hFullObservation
  have hObservationUpper := hDefect

  have hVariationSub : Internal.IsVariationValue F C' a b V := by
    refine ⟨hVariation.1,?_⟩
    change Internal.boundaryVariation F C' a b = ENNReal.ofReal V
    rw [hVariationRestriction]
    exact hVariation.2
  have hVariationObs' : Internal.IsVariationValue F C' C'.a0 C'.a1 Vobs :=
    hVariationObs
  have hVariationObsAB : Internal.IsVariationValue F C' a b Vobs := by
    simpa only [hA0,hA1] using hVariationObs'
  have hObsValue : Vobs=V :=
    intrinsicVariationValue_unique hVariationObsAB hVariationSub

  obtain ⟨Vwork,hVariationWork,hWork⟩ :=
    source_radiusCylinder_intrinsic_energy_work_integral_bound
      hSource hC' (a:=C'.a0) (b:=C'.a1) le_rfl hC'.1.le le_rfl
  have hVariationWorkAB : Internal.IsVariationValue F C' C'.a0 C'.a1 Vwork :=
    hVariationWork
  have hWorkValue : Vwork=V := by
    have hVariationWork' : Internal.IsVariationValue F C' a b Vwork := by
      simpa only [hA0,hA1] using hVariationWorkAB
    exact intrinsicVariationValue_unique hVariationWork' hVariationSub
  rw [hWorkValue] at hWork

  have hBalance := source_radiusCylinder_intrinsic_energy_flux_balance
    hSource hC' (a:=C'.a0) (b:=C'.a1) le_rfl hC'.1.le le_rfl
  have hQ0 : 0 ≤ Internal.intrinsicBoundaryEnergy F C' C'.a0 := by
    have hData := source_radiusCylinder_intrinsic_energy_work_data hSource hC'
    dsimp only at hData
    rcases hData with ⟨_,_,_,hPointwise⟩
    exact (hPointwise C'.a0 ⟨le_rfl,hC'.1.le⟩).1
  have hObservationForRecurrence :
      δ*Internal.intrinsicBoundaryEnergy F C' C'.a0 ≤
        (∫ u in Set.Icc C'.a0 C'.a1,
          (Internal.boundaryTrace C' F.zeta u -
            Internal.boundaryTrace C' F.nu u * Internal.boundaryTrace C' (scalarRatio F) u)^2 /
              (-Internal.boundaryTrace C' F.nu u)) + H*C'.radius*V^2 := by
    calc
      δ*Internal.intrinsicBoundaryEnergy F C' C'.a0 ≤
          Internal.boundaryObservation F C' c0 C'.a0 C'.a1 := hObservationLower
      _ ≤ (∫ u in Set.Icc C'.a0 C'.a1,
          (Internal.boundaryTrace C' F.zeta u -
            Internal.boundaryTrace C' F.nu u * Internal.boundaryTrace C' (scalarRatio F) u)^2 /
              (-Internal.boundaryTrace C' F.nu u)) +
            Internal.boundaryDuration F C' C'.a0 C'.a1*Vobs^2 := hObservationUpper
      _ = (∫ u in Set.Icc C'.a0 C'.a1,
          (Internal.boundaryTrace C' F.zeta u -
            Internal.boundaryTrace C' F.nu u * Internal.boundaryTrace C' (scalarRatio F) u)^2 /
              (-Internal.boundaryTrace C' F.nu u)) + H*C'.radius*V^2 := by
          rw [hDuration',hObsValue]

  have hArithmetic := intrinsic_energy_recurrence_arithmetic
    hC'.2.1.le hQ0 hVariationSub.1 hδ hδle hH hBalance
    hObservationForRecurrence hWork
  have hRecurrenceSub :
      Internal.intrinsicBoundaryEnergy F C' C'.a1 ≤
        q*Internal.intrinsicBoundaryEnergy F C' C'.a0 + Cwork*C'.radius*V^2 := by
    simpa only [q,Cwork] using hArithmetic.2.2.2
  have hRecurrence :
      Internal.intrinsicBoundaryEnergy F C b ≤
        q*Internal.intrinsicBoundaryEnergy F C a + Cwork*C.radius*V^2 := by
    calc
      Internal.intrinsicBoundaryEnergy F C b =
          Internal.intrinsicBoundaryEnergy F C' b := (hEnergyRestriction b).symm
      _ ≤ q*Internal.intrinsicBoundaryEnergy F C' a + Cwork*C'.radius*V^2 := by
        simpa only [hA0,hA1] using hRecurrenceSub
      _ = q*Internal.intrinsicBoundaryEnergy F C a + Cwork*C.radius*V^2 := by
        rw [hEnergyRestriction a,hRadius]
  exact hRecurrence

end ExtensionPrinciple.Proofs
