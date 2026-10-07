import Mathlib

/-! Abstract radius-power absorption shared by the incoming and outgoing
remainder derivative estimates, latest TeX1357–1373. Actual consumers must
prove the certified cutoff; this conditional algebra is not a node closure. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem smallMass_remainder_power_absorption {M r A : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hA : 0 ≤ A) (hCutoff : 32*M ≤ r) :
    A*M^2*r^(-(5:ℝ)/2) ≤ (A/32)*M*r^(-(3:ℝ)/2) := by
  have hRatio : M/r ≤ (1:ℝ)/32 := by
    apply (div_le_iff₀ hr).mpr
    linarith only [hCutoff]
  have hExponent : -(5:ℝ)/2 = -(3:ℝ)/2 - 1 := by ring
  have hPower : r^(-(5:ℝ)/2) = r^(-(3:ℝ)/2)/r := by
    rw [hExponent,Real.rpow_sub hr,Real.rpow_one]
  have hFactor : 0 ≤ A*M*r^(-(3:ℝ)/2) :=
    mul_nonneg (mul_nonneg hA hM) (Real.rpow_nonneg hr.le _)
  calc
    A*M^2*r^(-(5:ℝ)/2) = (A*M*r^(-(3:ℝ)/2))*(M/r) := by
      rw [hPower]
      ring
    _ ≤ (A*M*r^(-(3:ℝ)/2))*((1:ℝ)/32) :=
      mul_le_mul_of_nonneg_left hRatio hFactor
    _ = (A/32)*M*r^(-(3:ℝ)/2) := by ring

end ExtensionPrinciple.Proofs
