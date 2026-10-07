import ExtensionPrinciple.Proofs.DomainTranslation

/-! Derivative-preserving simultaneous translation.
Source: latest TeX lines 58–117 and 1931–1945. These generic calculus rules
use the actual translated slices; they do not infer a derivative from a
singleton or impose regularity on ambient representatives outside their domains. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem shiftPoint_contDiff (c : ℝ) : ContDiff ℝ 1 (shiftPoint c) := by
  change ContDiff ℝ 1 (fun p : Point => p + (c, c))
  exact contDiff_id.add contDiff_const

theorem translatedField_C1On {D : TriangleDomain} {f : ScalarField}
    (c : ℝ) (hC1 : C1On D f) :
    C1On (translatedDomain c D) (translatedField c f) := by
  exact hC1.comp (shiftPoint_contDiff c).contDiffOn
    (fun p hp => (translatedDomain_points_iff c D p).mp hp)

theorem translatedField_continuousOn {D : TriangleDomain} {f : ScalarField}
    (c : ℝ) (hCont : ContinuousOn (fun p : Point => f p.1 p.2) D.points) :
    ContinuousOn (fun p : Point => translatedField c f p.1 p.2)
      (translatedDomain c D).points := by
  exact hCont.comp (shiftPoint_contDiff c).continuous.continuousOn
    (fun p hp => (translatedDomain_points_iff c D p).mp hp)

theorem hasULaw_translatedField {D : TriangleDomain} {f rhs : ScalarField}
    {S : Set Point} (c : ℝ) (hLaw : HasULaw D f rhs S) :
    HasULaw (translatedDomain c D) (translatedField c f)
      (translatedField c rhs) (shiftPoint c ⁻¹' S) := by
  intro p hp
  have hOuter : HasDerivWithinAt (fun u => f u (p.2 + c))
      (rhs (p.1 + c) (p.2 + c)) (D.uSlice (p.2 + c)) (p.1 + c) :=
    hLaw (shiftPoint c p) hp
  have hInner : HasDerivWithinAt (fun u : ℝ => u + c) 1
      ((translatedDomain c D).uSlice p.2) p.1 :=
    ((hasDerivAt_id p.1).add_const c).hasDerivWithinAt
  have hMap : Set.MapsTo (fun u : ℝ => u + c)
      ((translatedDomain c D).uSlice p.2) (D.uSlice (p.2 + c)) :=
    fun u hu => (translatedDomain_uSlice_iff c D u p.2).mp hu
  simpa only [translatedField, Function.comp_def, mul_one] using
    hOuter.comp p.1 hInner hMap

theorem hasVLaw_translatedField {D : TriangleDomain} {f rhs : ScalarField}
    {S : Set Point} (c : ℝ) (hLaw : HasVLaw D f rhs S) :
    HasVLaw (translatedDomain c D) (translatedField c f)
      (translatedField c rhs) (shiftPoint c ⁻¹' S) := by
  intro p hp
  change HasDerivWithinAt (fun v : ℝ => f (p.1 + c) (v + c))
    (rhs (p.1 + c) (p.2 + c)) ((translatedDomain c D).vSlice p.1) p.2
  have hOuter : HasDerivWithinAt (fun v : ℝ => f (p.1 + c) v)
      (rhs (p.1 + c) (p.2 + c)) (D.vSlice (p.1 + c)) (p.2 + c) :=
    hLaw (shiftPoint c p) hp
  have hInner : HasDerivWithinAt (fun v : ℝ => v + c) 1
      ((translatedDomain c D).vSlice p.1) p.2 :=
    ((hasDerivAt_id p.2).add_const c).hasDerivWithinAt
  have hMap : Set.MapsTo (fun v : ℝ => v + c)
      ((translatedDomain c D).vSlice p.1) (D.vSlice (p.1 + c)) :=
    fun v hv => (translatedDomain_vSlice_iff c D p.1 v).mp hv
  simpa only [Function.comp_def, mul_one] using
    hOuter.comp p.2 hInner hMap

end ExtensionPrinciple.Proofs
