import IU1077Algebra
import Mathlib.Analysis.InnerProductSpace.l2Space
set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section

variable {D : Type} [Group D]

abbrev HSpace (D : Type) := lp (fun _ : D => ℂ) 2

/-- A Kazhdan pair for a discrete group, quantified over all complex
Hilbert spaces in the carrier universe, using genuine unitary operators. -/
def Kazhdan (D : Type) [Group D] : Prop :=
  ∃ (S : Finset D) (ε : ℝ), 0 < ε ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : D →* V ≃ₗᵢ[ℂ] V) (v : V), v ≠ 0 →
      (∀ d ∈ S, ‖ρ d v - v‖ < ε * ‖v‖) → ∃ w : V, w ≠ 0 ∧ ∀ d, ρ d w = w

theorem pos_two : 0 < (2 : ℝ≥0∞).toReal := by norm_num

def reg (g : D) (v : HSpace D) : HSpace D :=
  ⟨fun d => v.val (g⁻¹ * d),memℓp_gen
    ((Equiv.mulLeft g⁻¹).summable_iff.mpr (lp.hasSum_norm pos_two v).summable)⟩

theorem reg_mul (a b : D) (v : HSpace D) : reg (a*b) v = reg a (reg b v) := by
  apply lp.ext
  funext d
  change v.val ((a*b)⁻¹ * d) = v.val (b⁻¹ * (a⁻¹ * d))
  rw [mul_inv_rev,mul_assoc]

theorem reg_one (v : HSpace D) : reg 1 v = v := by
  apply lp.ext
  funext d
  change v.val (1⁻¹ * d) = _
  rw [inv_one,one_mul]

def regular (D : Type) [Group D] : D →* HSpace D ≃ₗᵢ[ℂ] HSpace D where
  toFun g := {
    toLinearEquiv := {
      toFun := reg g
      invFun := reg g⁻¹
      left_inv := fun v => by rw [← reg_mul,inv_mul_cancel,reg_one]
      right_inv := fun v => by rw [← reg_mul,mul_inv_cancel,reg_one]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    norm_map' := by
      intro v
      rw [lp.norm_eq_tsum_rpow pos_two,lp.norm_eq_tsum_rpow pos_two v]
      exact congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal))
        ((Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖v.val i‖ ^ (2 : ℝ≥0∞).toReal)) }
  map_one' := LinearIsometryEquiv.ext reg_one
  map_mul' a b := LinearIsometryEquiv.ext (reg_mul a b)

theorem regular_fixed [Infinite D] {v : HSpace D} (h : ∀ g, regular D g v = v) :
    v = 0 := by
  have he (d : D) : v.val d = v.val 1 := by
    have hh := congrFun (congrArg (Subtype.val : HSpace D → D → ℂ) (h d)) d
    change v.val (d⁻¹ * d) = v.val d at hh
    rw [inv_mul_cancel] at hh
    exact hh.symm
  have hs := (lp.hasSum_norm pos_two v).summable
  simp_rw [he] at hs
  have hz := (summable_const_iff _).mp hs
  have hv : v.val 1 = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _).ne' hz
  exact lp.ext (funext (fun d => (he d).trans hv))

/-- Finite generation of the second moving factor follows from its two
printed properties, without a finite-generation assumption. -/
theorem kazhdan_fg [Infinite D] (hd : QuasiFinite D) (h : Kazhdan D) : Group.FG D := by
  obtain ⟨S,ε,hε,hk⟩ := h
  refine Group.fg_iff.mpr ⟨S,?_,S.finite_toSet⟩
  let H := Subgroup.closure (S : Set D)
  by_contra htop
  have hf : (H : Set D).Finite := Set.finite_coe_iff.mp (hd H htop)
  let v : HSpace D := ⟨fun d => if d ∈ H then 1 else 0,memℓp_gen
    (summable_of_ne_finset_zero (s := hf.toFinset) (by
      intro d hd'
      rw [Set.Finite.mem_toFinset] at hd'
      change d ∉ H at hd'
      simp [hd']))⟩
  have hv : v ≠ 0 := by
    intro he
    have hh := congrFun (congrArg (Subtype.val : HSpace D → D → ℂ) he) 1
    change (if (1:D) ∈ H then (1:ℂ) else 0) = 0 at hh
    simp at hh
  have hi (g : D) (hg : g ∈ S) : regular D g v = v := by
    have hg' : g ∈ H := Subgroup.subset_closure hg
    apply lp.ext
    funext d
    change (if g⁻¹ * d ∈ H then (1:ℂ) else 0) = (if d ∈ H then 1 else 0)
    rw [H.mul_mem_cancel_left (H.inv_mem hg')]
  obtain ⟨w,hw,hw'⟩ := hk _ (regular D) v hv (fun g hg => by
    rw [hi g hg, sub_self, norm_zero]
    exact mul_pos hε (norm_pos_iff.mpr hv))
  exact hw (regular_fixed hw')

end
end IU1077
