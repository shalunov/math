module
public import ScalarBank14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open ScalarCode
variable {S : Type} {n : ℕ}

def flow (c a : Fin n→ScalarCode S) (x : S) (t : ℝ) := ∑i,(c i).run x t*Real.exp ((a i).run x t)

theorem flow_analytic (c a : Fin n→ScalarCode S) (x : S) : AnalyticOnNhd ℝ (flow c a x) univ := by
  intro t _
  unfold flow;apply Finset.analyticAt_fun_sum
  intro i _
  exact ((c i).analytic x t (mem_univ _)).mul ((show AnalyticAt ℝ Real.exp ((a i).run x t) by fun_prop).comp ((a i).analytic x t (mem_univ _)))

def flowStep (u c k a : ScalarCode S) := (u.mul c.delta).sub (c.mul u.delta) |>.add ((u.mul c).mul (a.delta.sub k.delta))
def normalized (u c k a : ScalarCode S) (x : S) (t : ℝ) :=
  c.run x t/u.run x t * Real.exp (a.run x t-k.run x t)

theorem norm_flow_deriv (u c k a : ScalarCode S) (x : S) {t : ℝ} (hn : u.run x t≠0) :
    HasDerivAt (normalized u c k a x)
      ((flowStep u c k a).run x t*Real.exp (a.run x t-k.run x t)/((1+t^2)*(u.run x t)^2)) t := by
  convert! ((c.deriv x t).div (u.deriv x t) hn).mul (((a.deriv x t).sub (k.deriv x t)).exp) using 1
  simp only [flowStep,run,Pi.sub_apply,Pi.div_apply]
  field_simp <;> ring

def combined {n : ℕ} (c a : Fin (n+1)→ScalarCode S) (x : S) (t : ℝ) :=
  1+∑i : Fin n, normalized (c 0) (c i.succ) (a 0) (a i.succ) x t

theorem restore {n : ℕ} (c a : Fin (n+1)→ScalarCode S) (x : S) {t:ℝ} (hn : (c 0).run x t≠0) :
    flow c a x t=(c 0).run x t*Real.exp ((a 0).run x t)*combined c a x t := by
  unfold combined flow
  rw [Fin.sum_univ_succ,mul_add,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold normalized
  rw [Real.exp_sub];field_simp

theorem combined_deriv {n : ℕ} (c a : Fin (n+1)→ScalarCode S) (x : S) {t : ℝ} (hn : (c 0).run x t≠0) :
    HasDerivAt (combined c a x)
      (flow (fun i : Fin n => flowStep (c 0) (c i.succ) (a 0) (a i.succ))
        (fun i => (a i.succ).sub (a 0)) x t/((1+t^2)*((c 0).run x t)^2)) t := by
  unfold flow;rw [Finset.sum_div]
  exact (HasDerivAt.fun_sum (fun i _ => norm_flow_deriv (c 0) (c i.succ) (a 0) (a i.succ) x hn)).const_add 1

/-- Mixed real family, globally and *uniformly* in arbitrary parameters:
sums of arbitrary scalar polynomial coefficients in t and atan(t) times
exponentials of arbitrary other such polynomials. Exponential arguments need
not be linear, monotone or distinct. No o-minimality or external theorem. -/
theorem flow_uniform (n : ℕ) (c a : Fin n→ScalarCode S) :
    ∃K,∀x,(∃t,flow c a x t≠0) → Size (fun t => flow c a x t=0) K := by
  classical
  induction n with
  | zero => exact ⟨0,fun x h => by simp [flow] at h⟩
  | succ n ih =>
    let u := c 0
    let d := fun i : Fin n => flowStep u (c i.succ) (a 0) (a i.succ)
    let b := fun i : Fin n => (a i.succ).sub (a 0)
    obtain ⟨K,hK⟩ := u.uniform
    obtain ⟨J,hJ⟩ := ih d b
    obtain ⟨L,hL⟩ := ih (fun i => c i.succ) (fun i => a i.succ)
    refine ⟨L+2*K+J+1,fun x hn => ?_⟩
    by_cases trivial : ∀t,u.run x t=0
    · have eq : flow c a x=flow (fun i => c i.succ) (fun i => a i.succ) x := by
        funext t;unfold flow;rw [Fin.sum_univ_succ,trivial t];simp
      rw [eq] at hn ⊢
      exact (hL x hn).mono (by omega)
    push Not at trivial
    let E := (finite_zero (hK x trivial)).toFinset
    have atE (t) : t∉E ↔ u.run x t≠0 := by simp [E]
    have card : E.card≤K := hK x trivial E (fun t ht => by simpa [E] using ht)
    let g := fun t => flow d b x t/((1+t^2)*(u.run x t)^2)
    have hd (t) (ht : t∉E) : HasDerivAt (combined c a x) (g t) t := combined_deriv c a x ((atE t).mp ht)
    have zero (t) (ht : t∉E) : flow c a x t=0 ↔ combined c a x t=0 := by
      have h : (c 0).run x t≠0 := (atE t).mp ht
      rw [restore c a x h];simp [h]
    by_cases nonconst : ∃t, flow d b x t≠0
    · have size : Size (fun t => g t=0 ∧ t∉E) J := by
        intro s hs
        apply hJ x nonconst s
        intro t ht;obtain ⟨h,he⟩ := hs t ht
        exact (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (by positivity) (pow_ne_zero _ ((atE t).mp he)))
      exact (pole_rolle E zero hd size).mono (by omega)
    push Not at nonconst
    have h0 (t) (ht : t∉E) : HasDerivAt (combined c a x) 0 t := by simpa [g,nonconst] using hd t ht
    exact (pole_constant E (no_interior (flow_analytic c a x) hn) zero h0).mono (by omega)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
