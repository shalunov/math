import Lipecki.Criterion

/-! Positivity is essential. Subtracting the appropriate endpoint evaluation
allows the two limits to agree for signed lifts. -/
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

namespace Signed

def adjusted (f : C(S,ℝ)) (z : S) := f z - f (endPt (color z)) + f (endPt false)

theorem adjusted_continuous (f : C(S,ℝ)) : Continuous (adjusted f) :=
  (f.continuous.sub (f.continuous.comp
    ((continuous_of_discreteTopology (f:=endPt)).comp color.continuous))).add continuous_const

theorem at_infinity (f : C(S,ℝ)) {z : S} (v : p z = infinity) :
    adjusted f z = f (endPt false) := by
  have e : z = endPt (color z) := Subtype.ext (Prod.ext v rfl)
  unfold adjusted
  rw [show f z = f (endPt (color z)) from congrArg f e,sub_self,zero_add]

theorem constant_fibres (f : C(S,ℝ)) {z w : S} (e : p z = p w) :
    adjusted f z = adjusted f w := by
  rcases classify (p w) with h|⟨n,h⟩
  · exact (at_infinity f (e.trans h)).trans (at_infinity f h).symm
  exact congrArg (adjusted f) ((unique_fiber (e.trans h)).trans (unique_fiber h).symm)

def quotient (f : C(S,ℝ)) : C(X,ℝ) where
  toFun := adjusted f ∘ Function.surjInv proj_surj
  continuous_toFun := by
    apply (p.continuous.isClosedMap.isQuotientMap p.continuous proj_surj).continuous_iff.mpr
    exact (adjusted_continuous f).congr fun z =>
      constant_fibres f (Function.surjInv_eq proj_surj (p z)).symm

@[simp] theorem quotient_proj (f : C(S,ℝ)) (z : S) : quotient f (p z) = adjusted f z :=
  constant_fibres f (Function.surjInv_eq proj_surj (p z))

def descent : C(S,ℝ) →ₗ[ℝ] C(X,ℝ) where
  toFun := quotient
  map_add' f g := by
    ext x
    obtain ⟨z,rfl⟩ := proj_surj x
    simp only [ContinuousMap.add_apply,quotient_proj,adjusted]
    ring
  map_smul' c f := by
    ext x
    obtain ⟨z,rfl⟩ := proj_surj x
    simp only [ContinuousMap.smul_apply,RingHom.id_apply,quotient_proj,adjusted,smul_eq_mul]
    ring

theorem bounded (f : C(S,ℝ)) : ‖descent f‖ ≤ 3 * ‖f‖ := by
  apply ((descent f).norm_le (by positivity)).mpr
  intro x
  obtain ⟨z,rfl⟩ := proj_surj x
  change ‖quotient f (p z)‖ ≤ _
  rw [quotient_proj,adjusted]
  refine (norm_add_le _ _).trans ?_
  have s := norm_sub_le (f z) (f (endPt (color z)))
  linarith [f.norm_coe_le_norm z,f.norm_coe_le_norm (endPt (color z)),f.norm_coe_le_norm (endPt false)]

def operator : Charge X →L[ℝ] Charge S := transpose (descent.mkContinuous 3 bounded)

theorem signed_extension (μ : Charge X) (f : C(X,ℝ)) :
    operator μ (f.comp p) = μ f := by
  change μ (quotient (f.comp p)) = _
  apply congrArg μ
  ext x
  obtain ⟨z,rfl⟩ := proj_surj x
  rw [quotient_proj,adjusted]
  simp

theorem correction (n : ℕ) :
    operator (dirac (point n)) = dirac (atom n) - dirac (endPt (tag n)) + dirac (endPt false) := by
  apply charge_ext
  intro f
  exact quotient_proj f (atom n)

theorem fails_positive : ¬Positive (operator (dirac (point 0))) := by
  intro v
  have h := unique_positive v (n:=0) (fun _ => signed_extension _ _)
  have t := congrArg (fun ρ : Charge S => ρ evenTest) h
  change quotient evenTest (p (atom 0)) = evenTest (atom 0) at t
  rw [quotient_proj,adjusted,color_atom,show tag 0 = true from even_tag 0] at t
  have e : evenTest (endPt true) = 1 := flag_one (U:=⟨_,even_clopen⟩) rfl
  have d : evenTest (endPt false) = 0 := flag_zero (U:=⟨_,even_clopen⟩) Bool.false_ne_true
  rw [e,d] at t
  linarith

end Signed
end Lipecki
