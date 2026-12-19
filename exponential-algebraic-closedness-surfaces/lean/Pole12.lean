module
public import Laws12
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns
variable {f F : ℝ → ℝ} {a b n : ℝ} {p q : ℝ[X]}

theorem Flow.finite (h : Flow f F a) (lim : Tendsto f (𝓝[≠] a) (𝓝 b)) : Flat F a := by
  rcases h with j|⟨hi,hn,_⟩
  · exact j.2
  have k := (lim.mul hi).congr' (f₂ := fun _ => (1 : ℝ))
    (hn.mono fun _ e => mul_inv_cancel₀ e)
  exact ((one_ne_zero : (1:ℝ) ≠ 0) (by simpa using tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) k)).elim

theorem Flow.pole (h : Flow f F a)
    (lim : Tendsto (fun x => (x-a)*f x) (𝓝[≠] a) (𝓝 b)) (hb : b ≠ 0) :
    Flat (fun x => sgn b * sgn (x-a) - F x) a := by
  rcases h with ⟨⟨c,hc⟩,_⟩|⟨_,_,k,hk⟩
  · have e : Tendsto (fun x => x-a) (𝓝[≠] a) (𝓝 0) := by
      simpa using ((continuous_id'.tendsto a).sub_const a).mono_left
        (nhdsWithin_le_nhds (s := {a}ᶜ))
    exact (hb (by simpa using tendsto_nhds_unique lim (e.mul hc))).elim
  refine ⟨k,?_⟩
  filter_upwards [sign_limit lim hb,hk,self_mem_nhdsWithin] with x hx ht hn
  have he : x-a ≠ 0 := sub_ne_zero.mpr hn
  have eq : sgn b * sgn (x-a) = sgn (f x) := by
    rw [← hx,← sgn_div,mul_div_cancel_left₀ _ he]
  rw [eq]
  exact ht

theorem order_lim (hp : p ≠ 0) (hr : p.IsRoot a) :
    Tendsto (fun x => (x-a)*ratio (derivative p) p x) (𝓝[≠] a)
      (𝓝 (p.rootMultiplicity a : ℝ)) := by
  obtain ⟨r,hrp,h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hr0 : r.eval a ≠ 0 := fun e => h (dvd_iff_isRoot.mpr e)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr hr).ne'
  rw [hm] at hrp ⊢
  have hlim : Tendsto (fun x => (↑(m+1:ℕ) : ℝ) + (x-a)*((derivative r).eval x/r.eval x))
      (𝓝[≠] a) (𝓝 (↑(m+1:ℕ) : ℝ)) := by
    have e := (tendsto_const_nhds (x := (↑(m+1:ℕ) : ℝ))).add
      (((continuous_id'.sub (continuous_const (y := a))).tendsto a).mul
        (((derivative r).continuous.tendsto a).div (r.continuous.tendsto a) hr0))
    simpa only [Pi.div_def,Pi.mul_def,Pi.add_def,Pi.sub_def,sub_self,zero_mul,add_zero]
      using e.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  apply hlim.congr'
  have hne : ∀ᶠ x in 𝓝[≠] a, r.eval x ≠ 0 :=
    ((r.continuous.tendsto a).mono_left nhdsWithin_le_nhds).eventually_ne hr0
  filter_upwards [self_mem_nhdsWithin,hne] with x hx he
  have hn : x-a ≠ 0 := sub_ne_zero.mpr hx
  rw [ratio,hrp,derivative_mul,derivative_pow,derivative_X_sub_C]
  simp only [eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,Nat.succ_sub_one,
    mul_one,pow_succ]
  field_simp

theorem root_flow (hp : p ≠ 0) (hr : p.IsRoot a)
    (h : Flow (ratio (derivative p * q) p) F a) :
    Flat (fun x => sgn (q.eval a) * sgn (x-a) - F x) a := by
  have lim := order_lim hp hr
  by_cases hq : q.eval a = 0
  · obtain ⟨r,hrq⟩ := dvd_iff_isRoot.mpr (show q.IsRoot a from hq)
    have hf : Flat F a := by
      apply h.finite
      apply (lim.mul ((r.continuous.tendsto a).mono_left nhdsWithin_le_nhds)).congr'
      exact Eventually.of_forall fun x => by
        simp only [ratio,hrq,eval_mul,eval_sub,eval_X,eval_C,div_eq_mul_inv]
        ring
    obtain ⟨c,hc⟩ := hf
    refine ⟨-c,?_⟩
    filter_upwards [hc] with x hx
    simp [sgn,hq,hx]
  have hm : (0:ℝ) < p.rootMultiplicity a := by
    exact_mod_cast (rootMultiplicity_pos hp).mpr hr
  have e : Tendsto (fun x => (x-a)*ratio (derivative p * q) p x) (𝓝[≠] a)
      (𝓝 ((p.rootMultiplicity a : ℝ)*q.eval a)) := by
    apply (lim.mul ((q.continuous.tendsto a).mono_left nhdsWithin_le_nhds)).congr'
    exact Eventually.of_forall fun x => by simp only [ratio,eval_mul,div_eq_mul_inv]; ring
  have hf := h.pole e (mul_ne_zero hm.ne' hq)
  rw [← sgn_mul,show sgn (p.rootMultiplicity a : ℝ) = 1 by simp [sgn,hm],one_mul] at hf
  exact hf
end EAC.ResultI.Count.HP.Path.RealSigns
end
