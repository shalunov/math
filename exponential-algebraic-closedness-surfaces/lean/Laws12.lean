module
public import Flow12
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns
variable {f g u F : ℝ → ℝ} {a b c n : ℝ}

theorem Flow.shift (hf : Flow f F a) (h : Tendsto u (𝓝[≠] a) (𝓝 c))
    (he : ∀ᶠ x in 𝓝[≠] a, g x = f x + u x) : Flow g F a := by
  rcases hf with ⟨⟨d,hd⟩,hl⟩|⟨hi,hn,k,hk⟩
  · exact .inl ⟨⟨d+c,(hd.add h).congr' (he.mono fun _ hx => hx.symm)⟩,hl⟩
  let v := fun x => (1:ℝ) + u x * (f x)⁻¹
  have hv : Tendsto v (𝓝[≠] a) (𝓝 1) := by
    simpa [v] using (tendsto_const_nhds (x := (1:ℝ))).add (h.mul hi)
  have hp := hv.eventually_const_lt zero_lt_one
  have e : ∀ᶠ x in 𝓝[≠] a, g x = f x * v x := by
    filter_upwards [he,hn] with x hx hy
    rw [hx]
    dsimp [v]
    field_simp
  right
  refine ⟨?_,?_,k,?_⟩
  · have lim : Tendsto (fun x => (f x)⁻¹ / v x) (𝓝[≠] a) (𝓝 0) := by
      simpa only [Pi.div_def,zero_div] using hi.div hv one_ne_zero
    apply lim.congr'
    filter_upwards [e] with x hx
    rw [hx,mul_inv,div_eq_mul_inv]
  · filter_upwards [e,hp,hn] with x hx hy hz
    exact hx.symm ▸ mul_ne_zero hz (ne_of_gt hy)
  filter_upwards [e,hp,hk] with x hx hy hz
  rw [hx,← sgn_mul,show sgn (v x) = 1 by simp [sgn,hy],mul_one]
  exact hz

theorem Index.regular (h : Continuous f) : Index f 0 :=
  ⟨fun _ => 0,0,0,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl,
    by norm_num,fun a => .inl ⟨⟨_,(h.tendsto a).mono_left nhdsWithin_le_nhds⟩,
      0,Eventually.of_forall fun _ => rfl⟩⟩

theorem Index.shift (hf : Index f n) (h : Continuous u)
    (he : ∀ a, ∀ᶠ x in 𝓝[≠] a, g x = f x + u x) : Index g n := by
  obtain ⟨F,l,r,hl,hr,e,H⟩ := hf
  exact ⟨F,l,r,hl,hr,e,fun a => (H a).shift ((h.tendsto a).mono_left nhdsWithin_le_nhds) (he a)⟩

theorem Index.unique_zero (h : Index (fun _ => 0) n) : n = 0 := by
  obtain ⟨F,l,r,hl,hr,e,H⟩ := h
  have flat (a : ℝ) : Flat F a := by
    rcases H a with h|h
    · exact h.2
    exact (h.2.1.exists.choose_spec rfl).elim
  linarith [flat_ends flat hl hr]

theorem poly_near (p : ℝ[X]) (hp : p ≠ 0) (a : ℝ) :
    ∀ᶠ x in 𝓝[≠] a, p.eval x ≠ 0 := by
  obtain ⟨q,e,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hq' : q.eval a ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have h : ∀ᶠ x in 𝓝[≠] a, q.eval x ≠ 0 :=
    ((q.continuous.tendsto a).mono_left nhdsWithin_le_nhds).eventually_ne hq'
  filter_upwards [self_mem_nhdsWithin,h] with x hx hqx
  have hn : x ≠ a := hx
  rw [e,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hn)) hqx

def ratio (p q : ℝ[X]) (x : ℝ) := p.eval x / q.eval x

theorem Index.swap {p q : ℝ[X]} (h : Index (ratio p q) n)
    (hl : ∀ᶠ x in atBot, sgn (ratio p q x) = b)
    (hr : ∀ᶠ x in atTop, sgn (ratio p q x) = c) : Index (ratio q p) ((c-b)/2-n) := by
  by_cases hz : p = 0 ∨ q = 0
  · have e : ratio p q = fun _ => 0 := by rcases hz with h|h <;> simp [ratio,h,funext_iff]
    have j : ratio q p = fun _ => 0 := by rcases hz with h|h <;> simp [ratio,h,funext_iff]
    rw [e] at hl hr h
    rw [j,← hl.exists.choose_spec,← hr.exists.choose_spec,h.unique_zero]
    simpa using (Index.regular (f := fun _ => 0) continuous_const)
  have hn (a : ℝ) : ∀ᶠ x in 𝓝[≠] a, ratio p q x ≠ 0 := by
    filter_upwards [poly_near p (not_or.mp hz).1 a,poly_near q (not_or.mp hz).2 a] with x hx hy
    exact div_ne_zero hx hy
  rw [show ratio q p = fun x => (ratio p q x)⁻¹ by funext x; rw [ratio,ratio,inv_div]]
  exact h.flip hn hl hr
end EAC.ResultI.Count.HP.Path.RealSigns
end
