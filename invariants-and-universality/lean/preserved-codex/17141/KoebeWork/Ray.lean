import KoebeWork.RegularBase
import KoebeWork.Lift
import KoebeWork.Jump
import Mathlib.Tactic.Linarith

/-! The angular jump contributed by two distinct spokes of a vertex star. -/
namespace PlanarHost.Regular
open Real SimpleGraph unitInterval
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V} (J : Regular G)

def vec (d : G.Dart) := J.γ d J.ρ - J.p d.fst

def θ (d : G.Dart) := (J.vec d).arg

theorem vec_norm (d : G.Dart) : ‖J.vec d‖ = J.r := by
  rw [vec, ← dist_eq_norm, J.radius]

theorem vec_ne (d : G.Dart) : J.vec d ≠ 0 :=
  norm_pos_iff.mp (by rw [J.vec_norm]; exact J.pos)

theorem θ_inj (d e : G.Dart) (h : d.fst = e.fst) (ht : J.θ d = J.θ e) : d = e := by
  have he := (Complex.arg_eq_arg_iff (J.vec_ne d) (J.vec_ne e)).mp ht
  rw [J.vec_norm,J.vec_norm,div_self (Complex.ofReal_ne_zero.mpr J.pos.ne'),one_mul] at he
  unfold vec at he
  rw [h] at he
  by_contra hn
  have hn' : d.edge ≠ e.edge := fun eq =>
    ((G.dart_edge_eq_iff d e).mp eq).elim hn (fun hh => e.snd_ne_fst (by rw [hh] at h; exact h))
  rcases J.apart d e _ _ hn' (sub_left_inj.mp he) with ht'|ht'
  · exact J.gt.ne' ht'
  · exact (J.lt.trans_le (σ J.ρ).property.2).ne ht'

private theorem jump_arg {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x.arg ≠ y.arg) :
    (- (x/y)).arg = jump x.arg y.arg ∧ - (x/y) ∈ Complex.slitPlane := by
  have hl := abs_lt.mp (Complex.abs_arg_sub_arg_lt x y)
  have ht : -π < jump x.arg y.arg ∧ jump x.arg y.arg < π := by
    rw [jump, ite_eq_right hne]
    rcases lt_or_gt_of_ne hne with h|h
    · rw [ite_eq_right h.not_gt]; constructor <;> linarith
    · rw [ite_eq_left h]; constructor <;> linarith
  have eq : ((- (x/y)).arg : Angle) = (jump x.arg y.arg : Angle) := by
    rw [Complex.arg_neg_coe_angle (div_ne_zero hx hy), Complex.arg_div_coe_angle hx hy,
      jump,ite_eq_right hne]
    split
    · rw [Angle.coe_sub, Angle.coe_sub, sub_eq_add_neg _ (π : Angle),Angle.neg_coe_pi]
    · rw [Angle.coe_add,Angle.coe_sub]
  have he := congrArg Angle.toReal eq
  rw [Complex.arg_coe_angle_toReal_eq_arg,Angle.toReal_coe_eq_self_iff.mpr ⟨ht.1,ht.2.le⟩] at he
  refine ⟨he, ?_⟩
  have hlt := he.trans_lt ht.2
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : (-(x/y)).im = 0
  · left
    have hne' := neg_ne_zero.mpr (div_ne_zero hx hy)
    exact lt_of_le_of_ne ((Complex.arg_lt_pi_iff.mp hlt).resolve_right (not_not.mpr hi))
      (fun h => hne' (Complex.ext h.symm hi))
  exact Or.inr hi

private theorem slit_add {z : ℂ} (hz : z ∈ Complex.slitPlane) {s : ℝ} (hs : 0 < s) (u : I) :
    ((u : ℝ) : ℂ) + (s : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at *
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,add_zero,zero_add]
  exact hz.imp (fun h => add_pos_of_nonneg_of_pos u.property.1 (mul_pos hs h))
    (fun h => mul_ne_zero hs.ne' h)

theorem spokeWind (d e : G.Dart) (h : d.fst = e.fst) (hne : d ≠ e)
    (t : I) (ht : 0 < t) (ht' : t ≤ J.ρ) :
    wind (fun u => J.γ e (J.ρ * u) - J.γ d t) =
      (1 - ((t.val / J.ρ.val : ℝ) : ℂ) * (J.vec d / J.vec e)).arg - jump (J.θ d) (J.θ e) := by
  let z := - (J.vec d / J.vec e)
  let s := t.val / J.ρ.val
  have hp : 0 < s := div_pos (coe_pos.mpr ht) (coe_pos.mpr J.gt)
  obtain ⟨ha,hs⟩ := jump_arg (J.vec_ne d) (J.vec_ne e) (fun he => hne (J.θ_inj d e h he))
  let f (u : I) := ((u : ℝ) : ℂ) + (s : ℂ) * z
  have hc : Continuous (fun u => (f u).arg) := by
    have hf : Continuous f := by unfold f; fun_prop
    exact continuous_iff_continuousAt.mpr fun u =>
      (Complex.continuousAt_arg (x := f u) (slit_add hs hp u)).comp hf.continuousAt
  have he (u : I) : J.γ e (J.ρ * u) - J.γ d t = f u * J.vec e := by
    rw [J.ray e _ mul_le_left,J.ray d t ht']
    have hh : (↑(J.ρ * u) : ℝ) / J.ρ.val = u.val :=
      mul_div_cancel_left₀ _ (coe_pos.mpr J.gt).ne'
    rw [hh]
    change J.p e.fst + _ * J.vec e - (J.p d.fst + _ * J.vec d) = _
    rw [h]
    unfold f z s
    have hn := J.vec_ne e
    field_simp
    ring
  rw [wind_of_lift (q := fun u => (f u).arg + (J.vec e).arg)
    (hc.add continuous_const) (fun u => by
      rw [he, Complex.arg_mul_coe_angle (Complex.slitPlane_ne_zero (slit_add hs hp u))
        (J.vec_ne e),Angle.coe_add])]
  rw [add_sub_add_right_eq_sub]
  simp only [f,show (1 : I).val = 1 from rfl,show (0 : I).val = 0 from rfl,Complex.ofReal_one,Complex.ofReal_zero,zero_add,
    Complex.arg_real_mul _ hp]
  rw [show z.arg = jump (J.θ d) (J.θ e) from ha]
  simp [z,s,sub_eq_add_neg]

end
end PlanarHost.Regular
