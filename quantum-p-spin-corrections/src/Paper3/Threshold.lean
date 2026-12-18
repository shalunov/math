module

public import Paper3.Hyperbolic
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}

theorem c_pos : 0 < c :=
  div_pos (mul_pos (pow_pos a_pos _) (by linarith [tanh_two])) (by norm_num)

theorem err_pos (p : ℕ) : 0 < err p := Real.exp_pos _
theorem err_zero : Tendsto err atTop (𝓝 0) := by
  have he : err = fun p : ℕ => Real.exp (-(2*c))^p := by
    funext p
    rw [err,← Real.exp_nat_mul]; congr 1; ring
  rw [he]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith [c_pos]))

theorem edge_limit : Tendsto edge atTop (𝓝 a) := by
  have h₁ := (tendsto_const_nhds (x:=a^2) |>.sub (err_zero.const_mul 2)).sqrt
  simp only [mul_zero,sub_zero,Real.sqrt_sq a_pos.le] at h₁
  exact h₁

structure Ready (p : ℕ) : Prop where
  order : 10 ≤ p
  inside : 3/5 < a^2-2*err p

theorem ready : ∀ᶠ p in atTop, Ready p := by
  have h : 0 < (a^2-3/5)/2 := by rw [a_sq]; linarith [Real.log_two_gt_d9]
  filter_upwards [eventually_ge_atTop 10,err_zero.eventually_lt_const h] with p hp he
  exact ⟨hp,by linarith⟩

theorem Ready.square (hp : Ready p) : edge p ^ 2 = a^2-2*err p :=
  Real.sq_sqrt (by linarith [hp.inside])

theorem Ready.domain (hp : Ready p) : a/2 < edge p ∧ edge p < a := by
  have hh := hp.square
  have ha : a^2 < 1 := by rw [a_sq]; linarith [Real.log_two_lt_d9]
  have ht : 0 ≤ edge p := Real.sqrt_nonneg _
  constructor
  · nlinarith [hp.inside,a_pos]
  · nlinarith [a_pos,err_pos p]

theorem Ready.close (hp : Ready p) : 0 < edge p ∧ 0 < a-edge p ∧ a-edge p ≤ 2*err p/a := by
  obtain ⟨hx,hy⟩ := hp.domain
  have h : 0 < edge p := by linarith [a_pos]
  refine ⟨h,sub_pos.mpr hy,?_⟩
  rw [le_div_iff₀ a_pos]
  nlinarith [mul_nonneg (sub_pos.mpr hy).le h.le,hp.square]

def cost (p : ℕ) (v r : ℝ) := 2*v*r^p/(1+r^p)
theorem cost_mono {v u : ℝ} (h : v ≤ u) (p : ℕ) (hr : 0 ≤ r) : cost p v r ≤ cost p u r := by
  unfold cost
  gcongr

theorem small (hp : 10 ≤ p) (hr : 0 ≤ r) (hu : r ≤ 4/5) :
    cost p (a^2) r ≤ rate r := by
  have hk : r^(p-2) ≤ (4/5:ℝ)^8 :=
    (pow_le_pow_left₀ hr hu (p-2)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have ht : 2*a^2*r^(p-2) ≤ 1/2 := by
    have ha : a^2 < 1 := by rw [a_sq]; linarith [Real.log_two_lt_d9]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (pow_nonneg hr (p-2))]
  apply le_trans _ (quadratic (r:=r) ⟨hr,by linarith⟩)
  rw [cost,div_le_iff₀ (by positivity)]
  have he : r^p = r^(p-2)*r^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ p)]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg r),mul_nonneg (sq_nonneg r) (pow_nonneg hr p),
    congrArg (fun u => 2*a^2*u) he]

theorem intermediate {v : ℝ} (hv : 3/5 ≤ v) (hr : r ∈ Set.Icc (4/5:ℝ) 1)
    (hd : 4 ≤ (p:ℝ)*(1-r)) : h ((1-r)/2) < v * ratio (r^p) := by
  have hh := entropy_small (x:=(1-r)/2) ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have ht := tanh_two.trans_le ((tanh_mono (show 2 ≤ (p:ℝ)*(1-r)/2 by linarith)).trans
    (ratio_pow p (by linarith [hr.1] : 0 ≤ r)))
  nlinarith

theorem near_one {v : ℝ} (hv : a^2/4 ≤ v) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hd : (p:ℝ)*(1-r) ≤ 4) :
    h ((1-r)/2) - v * ratio (r^p) ≤ err p := by
  have h₀ := mul_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p) (sub_nonneg.mpr hr.2)
  have ht := (chord h₀ hd).trans (ratio_pow p hr.1)
  have hp : 0 ≤ (p:ℝ)*(1-r)*Real.tanh 2/4 :=
    div_nonneg (mul_nonneg h₀ (by linarith [tanh_two])) (by norm_num)
  have hs := mul_le_mul hv ht hp ((by positivity : (0:ℝ) ≤ a^2/4).trans hv)
  have he := entropy_ceiling (split_mem (r:=r) ⟨by linarith [hr.1],hr.2⟩) (2*c*p)
  refine le_trans ?_ (he.1.trans he.2)
  unfold c
  linarith
end Paper3.High
