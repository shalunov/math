module
public import Multiplicity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ}

def lead (d : ℕ) (a w : ℂ) : ℝ := (a*w^d).re
def envelope (d : ℕ) (a : ι → ℂ) (w : ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => lead d (a i) w)

theorem env_hit (d : ℕ) (a : ι → ℂ) (w : ℂ) :
    ∃ i, envelope d a w = lead d (a i) w := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι))
    (fun i => lead d (a i) w)
  exact ⟨i,hi⟩

theorem env_ge (d : ℕ) (a : ι → ℂ) (w : ℂ) (i : ι) :
    lead d (a i) w ≤ envelope d a w :=
  Finset.le_sup' (fun j => lead d (a j) w) (Finset.mem_univ i)

theorem env_cont (d : ℕ) (a : ι → ℂ) : Continuous (envelope d a) := by
  have h : Continuous (Finset.univ.sup' Finset.univ_nonempty (fun i => lead d (a i))) :=
    Continuous.finset_sup' _ (fun _ _ => by unfold lead; fun_prop)
  convert h using 1
  funext w
  simp [envelope,Finset.sup'_apply]

theorem right_direction (hd : 0 < d) {b : ℂ} (hb : b ≠ 0) :
    ∃ w : ℂ, ‖w‖ = 3/2 ∧ lead d b w > 0 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ hd
  have hn : v ≠ 0 := by
    intro h
    rw [h,zero_pow hd.ne'] at hv
    exact (inv_ne_zero hb) hv.symm
  let r : ℝ := (3/2)/‖v‖
  have hr : 0 < r := by unfold r; positivity
  refine ⟨(r : ℂ) * v,?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)
  · rw [lead,mul_pow,hv,mul_left_comm,mul_inv_cancel₀ hb,mul_one,← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact pow_pos hr d

theorem lead_tie (hd : 0 < d) (a : ι → ℂ) (hdif : ∃ i j, a i ≠ a j) :
    ∃ (w : ℂ) (i j : ι), ‖w‖ = 3/2 ∧ a i ≠ a j ∧
      envelope d a w = lead d (a i) w ∧ envelope d a w = lead d (a j) w := by
  classical
  let w₀ : ℂ := 3/2
  have hw₀ : ‖w₀‖ = 3/2 := by norm_num [w₀,norm_div]
  obtain ⟨i,hi⟩ := env_hit d a w₀
  let S := sphere (0 : ℂ) (3/2)
  let A := {w | envelope d a w = lead d (a i) w}
  let J := Finset.univ.filter fun j => a i ≠ a j
  let B := ⋃ j ∈ J, {w | lead d (a i) w ≤ lead d (a j) w}
  have ha : IsClosed A := isClosed_eq (env_cont d a) (by unfold lead; fun_prop)
  have hb : IsClosed B := isClosed_biUnion_finset (fun j _ =>
    isClosed_le (by unfold lead; fun_prop) (by unfold lead; fun_prop))
  have hc : S ⊆ A ∪ B := by
    intro z _
    obtain ⟨j,hj⟩ := env_hit d a z
    by_cases hij : a i = a j
    · exact Or.inl (by change envelope d a z = _; rwa [hij])
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,
        (env_ge d a z i).trans hj.le⟩)
  have he : (S ∩ B).Nonempty := by
    obtain ⟨j,hj⟩ : ∃ j, a i ≠ a j := by
      obtain ⟨b,c,hbc⟩ := hdif
      by_contra! h
      exact hbc ((h b).symm.trans (h c))
    obtain ⟨v,hv,hp⟩ := right_direction hd (sub_ne_zero.mpr (Ne.symm hj))
    refine ⟨v,mem_sphere_zero_iff_norm.mpr hv,mem_iUnion₂.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,?_⟩⟩
    rw [lead,sub_mul,Complex.sub_re] at hp
    exact (sub_pos.mp hp).le
  obtain ⟨w,hw,hw',hw''⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_sphere (by simp) (0 : ℂ) (3/2)) A B ha hb hc
    ⟨w₀,mem_sphere_zero_iff_norm.mpr hw₀,hi⟩ he
  obtain ⟨j,hj,hij⟩ := mem_iUnion₂.mp hw''
  exact ⟨w,i,j,mem_sphere_zero_iff_norm.mp hw,(Finset.mem_filter.mp hj).2,hw',
    le_antisymm (le_trans (show envelope d a w = _ from hw').le hij) (env_ge d a w j)⟩

theorem lead_deriv (d : ℕ) (b w v : ℂ) :
    HasDerivAt (fun t : ℝ => lead d b (w + t*v)) (b * (d*w^(d-1)*v)).re 0 := by
  have h := ((((hasDerivAt_id' ((0:ℝ) : ℂ)).mul_const v).const_add w).pow d).const_mul b
  simpa [lead,Pi.pow_apply] using h.real_of_complex

/-- The limit of scaled log moduli has a linear corner. -/
theorem corner (hd : 0 < d) (a : ι → ℂ) (hdif : ∃ i j, a i ≠ a j) (K : ℝ) :
    ∃ w u : ℂ, ‖w‖ = 3/2 ∧ ‖u‖ < 1/32 ∧
      2*envelope d a w + K*‖u‖^2 < envelope d a (w+u) + envelope d a (w-u) := by
  obtain ⟨w,i,j,hw,hij,hi,hj⟩ := lead_tie hd a hdif
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  let v := ((a i-a j) * ((d:ℂ)*w^(d-1)))⁻¹
  have he : a i * ((d:ℂ)*w^(d-1)*v) + a j * ((d:ℂ)*w^(d-1)*(-v)) = 1 := by
    rw [mul_neg,mul_neg,← sub_eq_add_neg,← sub_mul,← mul_assoc]
    exact mul_inv_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hij)
      (mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hn)))
  let f := fun t : ℝ => lead d (a i) (w+t*v) + lead d (a j) (w+t*(-v)) - K*‖v‖^2*t^2
  have hf : HasDerivAt f 1 0 := by
    have hh := ((lead_deriv d (a i) w v).add (lead_deriv d (a j) w (-v))).sub
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (K*‖v‖^2))
    simpa only [Pi.pow_apply,← Complex.add_re,he,Complex.one_re,show 2-1=1 from rfl,
      pow_one,mul_zero,zero_mul,sub_zero] using! hh
  by_contra! h
  have hm : IsLocalMax f 0 := by
    have hcont : Continuous (fun t : ℝ => ‖(t:ℂ)*v‖) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually_lt_const
      (show ‖((0:ℝ):ℂ)*v‖ < 1/32 by norm_num)] with t ht
    have hh := h w (t*v) hw ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hh
    change f t ≤ f 0
    simp only [f,Complex.ofReal_zero,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,sub_zero,mul_neg,← sub_eq_add_neg]
    linarith [env_ge d a (w+t*v) i,env_ge d a (w-t*v) j]
  exact one_ne_zero (hm.hasDerivAt_eq_zero hf)
end EAC.ResultI
end
