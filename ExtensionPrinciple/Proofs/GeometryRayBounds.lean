import ExtensionPrinciple.Proofs.GeometryRayCalculus
import ExtensionPrinciple.Proofs.LapseIdentities

/-! Finite incoming-ray geometry bounds from TeX lines 456–463.
All ray integrability and continuity facts are proved from the source
solution on compact segments; the only estimate input is the explicitly
stated CompleteBlueshiftBound. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

private theorem geometry_ray_segment_points {ui u v : ℝ}
    (huv : u < v) (hv0 : v < 0) :
    ∀ s ∈ Set.Icc ui u, (s, v) ∈ (originalTriangle ui).points := by
  intro s hs
  exact (originalTriangle_mem_iff ui (s, v)).mpr
    ⟨hs.1, hs.2.trans huv.le, lt_of_le_of_lt hs.2 (lt_trans huv hv0), le_of_lt hv0⟩

private theorem geometry_ray_segment_offAxis {ui u v : ℝ}
    (huv : u < v) (hv0 : v < 0) :
    ∀ s ∈ Set.Icc ui u, (s, v) ∈ (originalTriangle ui).offAxis := by
  intro s hs
  exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
    ⟨hs.1, lt_of_le_of_lt hs.2 huv, le_of_lt hv0⟩

/-- The lapse bounds on a finite incoming ray follow from the logarithmic
transport law and the complete blueshift bound. -/
theorem source_ray_lapse_exponential_bounds {ui u v B : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBound : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v < 0) :
    F.lambda ui v * Real.exp (-B) ≤ F.lambda u v ∧
      F.lambda u v ≤ F.lambda ui v := by
  have hLog := source_logLambda_ray_integral hSource hui huv hv0
  have hIntegral := source_blueshift_subsegment_integral_bound
    hSource hBound hB hui huv hv0
  have hSigns := hSource.2.2.1
  have hpStart := (originalTriangle_mem_iff ui (ui, v)).mpr
    ⟨le_rfl, hui.trans huv.le, lt_of_le_of_lt hui (lt_trans huv hv0), hv0.le⟩
  have hpEnd := (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui, le_of_lt huv, lt_trans huv hv0, le_of_lt hv0⟩
  have hStart : 0 < F.lambda ui v := (hSigns (ui, v) hpStart).1
  have hEnd : 0 < F.lambda u v := (hSigns (u, v) hpEnd).1
  have hRatioLog : Real.log (F.lambda u v / F.lambda ui v) =
      Real.log (F.lambda u v) - Real.log (F.lambda ui v) := by
    rw [Real.log_div (ne_of_gt hEnd) (ne_of_gt hStart)]
  have hLogRatio : Real.log (F.lambda u v / F.lambda ui v) =
      -(∫ s in ui..u, blueshiftDensity F s v) := by
    rw [hRatioLog, hLog]
  have hExpLow : Real.exp (-B) ≤ F.lambda u v / F.lambda ui v := by
    rw [← Real.exp_log (div_pos hEnd hStart)]
    exact Real.exp_le_exp.mpr (by rw [hLogRatio]; exact neg_le_neg hIntegral.2)
  have hExpHigh : F.lambda u v / F.lambda ui v ≤ 1 := by
    have hNonpos : -(∫ s in ui..u, blueshiftDensity F s v) ≤ 0 := neg_nonpos.mpr hIntegral.1
    have h := Real.exp_le_exp.mpr (show
        Real.log (F.lambda u v / F.lambda ui v) ≤ 0 by
      rw [hLogRatio]
      exact hNonpos)
    simpa [Real.exp_zero, Real.exp_log (div_pos hEnd hStart)] using h
  constructor
  · have hMul := (le_div_iff₀ hStart).mp hExpLow
    nlinarith [hMul]
  · exact (div_le_one hStart).mp hExpHigh

private def oneMinusMuULawRhs (F : NullFields) (u v : ℝ) : ℝ :=
  -(F.zeta u v) ^ 2 / (F.nu u v * F.r u v) +
    mu F u v * F.nu u v / ((1 - mu F u v) * F.r u v)

private def positiveRayTerm (F : NullFields) (u v : ℝ) : ℝ :=
  -(F.zeta u v) ^ 2 / (F.nu u v * F.r u v)

private theorem source_oneMinusMu_ray_log_lower_bound
    {ui u v B : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBound : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v < 0) :
    -B ≤ Real.log (1 - mu F u v) - Real.log (1 - mu F ui v) := by
  let I := Set.Icc ui u
  let Q := originalTriangle ui
  have hPoints := geometry_ray_segment_points (ui := ui) huv hv0
  have hOffAxis := geometry_ray_segment_offAxis (ui := ui) huv hv0
  have hSlice : I ⊆ Q.uSlice v := by
    intro s hs
    exact hPoints s hs
  have hEq : (fun s => oneMinusMuULawRhs F s v) =
      fun s => positiveRayTerm F s v - blueshiftDensity F s v := by
    funext s
    dsimp [oneMinusMuULawRhs, positiveRayTerm, blueshiftDensity]
    ring
  have hLaw : HasULaw Q (fun x y => Real.log (1 - mu F x y))
      (oneMinusMuULawRhs F) Q.offAxis := by
    intro p hp
    exact log_oneMinusMu_uLaw_on_domain hSource hp
  have hLogContinuous : ContinuousOn (fun s => Real.log (1 - mu F s v)) I := by
    have hMuJoint := hSource.2.1.2.2.1
    have hMuRay : ContinuousOn (fun s => mu F s v) I :=
      hMuJoint.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => hPoints s hs)
    refine (continuousOn_const.sub hMuRay).log ?_
    intro s hs
    have hSign := hSource.2.2.1 (s, v) (hPoints s hs)
    exact ne_of_gt (sub_pos.mpr hSign.2.2.2)
  have hRhsContinuous : ContinuousOn (fun s => oneMinusMuULawRhs F s v) I := by
    have hJoint := source_blueshiftDensity_continuousOn_offAxis hSource
    have hDensity : ContinuousOn (fun s => blueshiftDensity F s v) I :=
      hJoint.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => hOffAxis s hs)
    have hRegular := hSource.1
    have hNuC1 : C1On Q F.nu := hRegular.2.1
    have hZetaC1 : C1On Q F.zeta := hRegular.2.2.2.2
    change ContDiffOn ℝ 1 (fun p : Point => F.nu p.1 p.2) Q.points at hNuC1
    change ContDiffOn ℝ 1 (fun p : Point => F.zeta p.1 p.2) Q.points at hZetaC1
    have hNu := hNuC1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => hPoints s hs)
    have hZeta := hZetaC1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => hPoints s hs)
    have hR := hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => hPoints s hs)
    have hPositive : ContinuousOn (fun s => positiveRayTerm F s v) I := by
      dsimp [positiveRayTerm]
      refine (hZeta.pow 2).neg.div (hNu.mul hR) ?_
      intro s hs
      have hsOff := hOffAxis s hs
      rcases hSource with ⟨_, hCentre, hSigns, _⟩
      exact ne_of_lt (mul_neg_of_neg_of_pos (hSigns (s, v) hsOff.1).2.1
        (hCentre.2.2.2.2 (s, v) hsOff))
    rw [hEq]
    exact hPositive.sub hDensity
  have hFTC := intervalIntegral_of_hasULaw (D := Q)
    (f := fun x y => Real.log (1 - mu F x y))
    (rhs := oneMinusMuULawRhs F) (S := Q.offAxis)
    (a := ui) (b := u) (v := v) hui hSlice
    (fun s hs => hOffAxis s hs) hLogContinuous hRhsContinuous hLaw
  have hDensityContinuous : ContinuousOn (fun s => blueshiftDensity F s v) I := by
    have hJoint := source_blueshiftDensity_continuousOn_offAxis hSource
    exact hJoint.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => hOffAxis s hs)
  have hPositiveContinuous : ContinuousOn (fun s => positiveRayTerm F s v) I := by
    have hEqPositive : (fun s => positiveRayTerm F s v) =
        (fun s => oneMinusMuULawRhs F s v) + (fun s => blueshiftDensity F s v) := by
      funext s
      rw [hEq]
      change positiveRayTerm F s v =
        (positiveRayTerm F s v - blueshiftDensity F s v) + blueshiftDensity F s v
      ring
    rw [hEqPositive]
    exact hRhsContinuous.add hDensityContinuous
  have hPositiveIntegrable : IntervalIntegrable (fun s => positiveRayTerm F s v)
      volume ui u := hPositiveContinuous.intervalIntegrable_of_Icc hui
  have hDensityIntegrable : IntervalIntegrable (fun s => blueshiftDensity F s v)
      volume ui u := hDensityContinuous.intervalIntegrable_of_Icc hui
  have hIntegralSplit :
      (∫ s in ui..u, (positiveRayTerm F s v - blueshiftDensity F s v)) =
        (∫ s in ui..u, positiveRayTerm F s v) -
          ∫ s in ui..u, blueshiftDensity F s v :=
    intervalIntegral.integral_sub hPositiveIntegrable hDensityIntegrable
  have hIntegralIdentity :
      Real.log (1 - mu F u v) - Real.log (1 - mu F ui v) =
        (∫ s in ui..u, positiveRayTerm F s v) -
          (∫ s in ui..u, blueshiftDensity F s v) := by
    rw [hEq] at hFTC
    rw [hIntegralSplit] at hFTC
    exact hFTC
  have hPositiveNonneg : ∀ s ∈ I, 0 ≤ positiveRayTerm F s v := by
    intro s hs
    have hp := hOffAxis s hs
    rcases hSource with ⟨_, hCentre, hSigns, _⟩
    have hNu : F.nu s v < 0 := (hSigns (s, v) hp.1).2.1
    have hR : 0 < F.r s v := hCentre.2.2.2.2 (s, v) hp
    dsimp [positiveRayTerm]
    exact div_nonneg_of_nonpos
      (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg hNu.le hR.le)
  have hPositiveIntegral : 0 ≤ ∫ s in ui..u, positiveRayTerm F s v :=
    intervalIntegral.integral_nonneg hui hPositiveNonneg
  have hDensityBound := source_blueshift_subsegment_integral_bound
    hSource hBound hB hui huv hv0
  rw [hIntegralIdentity]
  calc
    -B ≤ -((∫ s in ui..u, blueshiftDensity F s v)) := by linarith [hDensityBound.2]
    _ ≤ (∫ s in ui..u, positiveRayTerm F s v) -
        (∫ s in ui..u, blueshiftDensity F s v) := by linarith [hPositiveIntegral]

/-- The incoming-ray lower bound for `1 - μ`, together with its exponential
form used in the geometric estimates. -/
theorem source_ray_oneMinusMu_exponential_lower_bound
    {ui u v B : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBound : Internal.CompleteBlueshiftBound ui F B) (hB : 0 ≤ B)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v < 0) :
    (1 - mu F ui v) * Real.exp (-B) ≤ 1 - mu F u v := by
  have hLog := source_oneMinusMu_ray_log_lower_bound hSource hBound hB hui huv hv0
  have hSigns := hSource.2.2.1
  have hpStart := (originalTriangle_mem_iff ui (ui, v)).mpr
    ⟨le_rfl, hui.trans huv.le, lt_of_le_of_lt hui (lt_trans huv hv0), hv0.le⟩
  have hStart : 0 < 1 - mu F ui v := sub_pos.mpr (hSigns (ui, v) hpStart).2.2.2
  have hEnd := (originalTriangle_mem_iff ui (u, v)).mpr
    ⟨hui, le_of_lt huv, lt_trans huv hv0, le_of_lt hv0⟩
  have hEndPos : 0 < 1 - mu F u v := sub_pos.mpr (hSigns (u, v) hEnd).2.2.2
  have hRatioLog : Real.log ((1 - mu F u v) / (1 - mu F ui v)) =
      Real.log (1 - mu F u v) - Real.log (1 - mu F ui v) := by
    rw [Real.log_div (ne_of_gt hEndPos) (ne_of_gt hStart)]
  have hExp := Real.exp_le_exp.mpr (show
      -B ≤ Real.log ((1 - mu F u v) / (1 - mu F ui v)) by
    rw [hRatioLog]
    exact hLog)
  rw [Real.exp_log (div_pos hEndPos hStart)] at hExp
  have hMul := (le_div_iff₀ hStart).mp hExp
  nlinarith [hMul]

end ExtensionPrinciple.Proofs
