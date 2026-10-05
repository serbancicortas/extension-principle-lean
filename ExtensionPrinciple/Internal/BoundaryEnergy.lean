import ExtensionPrinciple.Internal.CylinderChart

/-! Literal energy, observation and variation definitions only. Graph ownership P08.
Source TeX 223–235,803–818,920–929,1589–1603. No balance law is proved or assumed. -/
noncomputable section
namespace ExtensionPrinciple.Internal
open MeasureTheory
open scoped ENNReal

/-- psi=r(phi-c); no auxiliary response object or characteristic choice. -/
def shiftedScalar (F : NullFields) (c : ℝ) : ScalarField :=
  fun u v => F.r u v * (F.phi u v - c)

/-- Literal shifted energy at the fixed radius. -/
def shiftedBoundaryEnergy (F : NullFields) (C : RadiusCylinder) (c u : ℝ) : ℝ :=
  C.radius / 2 * ((boundaryTrace C F.phi u - c)^2 -
    Real.log (1 - boundaryTrace C (mu F) u))

/-- Intrinsic energy Q_b, independent of the scalar shift c. -/
def intrinsicBoundaryEnergy (F : NullFields) (C : RadiusCylinder) (u : ℝ) : ℝ :=
  C.radius / 2 * ((boundaryTrace C (scalarRatio F) u)^2 -
    Real.log (1 - boundaryTrace C (mu F) u))

/-- Source invariant boundary integral, expressed through the original first-order fields.
psi_r=A-c and psi_u-nu*psi_r=zeta-nu*T; no boundary derivative is postulated. -/
def boundaryObservation (F : NullFields) (C : RadiusCylinder) (c a b : ℝ) : ℝ :=
  ∫ u in Set.Icc a b,
    (-boundaryTrace C F.nu u) * (boundaryTrace C (alphaRatio F) u - c)^2 +
    (boundaryTrace C F.zeta u - boundaryTrace C F.nu u *
      boundaryTrace C (scalarRatio F) u)^2 / (-boundaryTrace C F.nu u)

/-- Actual extended total variation, supremum over ordered finite partitions. -/
def boundaryVariation (F : NullFields) (C : RadiusCylinder) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn (boundaryTrace C (alphaRatio F)) (Set.Icc a b)

/-- A finite nonnegative real equal to the actual variation, not a toReal fallback. -/
def IsVariationValue (F : NullFields) (C : RadiusCylinder) (a b V : ℝ) : Prop :=
  0 ≤ V ∧ boundaryVariation F C a b = ENNReal.ofReal V

end ExtensionPrinciple.Internal
