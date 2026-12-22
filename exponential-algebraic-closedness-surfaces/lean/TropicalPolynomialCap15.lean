module
public import TropicalAmoebaFan15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open Count.HP.Uniform.SurfaceSigns

private theorem upper_sign (P:MvPolynomial (Fin 2) ℝ) :
    ∃D:ℕ,∃s:Fin 3,∀u:ℝ→ℝ,(∀ᶠ t:ℝ in atTop,(D:ℝ)*t≤u t)→
    ∀ᶠ t:ℝ in atTop,sgn3 (eval ![Real.exp t,Real.exp (u t)] P)=s := by
  classical
  by_cases h:P=0
  · subst P;exact ⟨0,sgn3 0,fun _ _=>by simp⟩
  have hn:P.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (by simpa using h)
  obtain ⟨b,hb,best⟩:=P.support.exists_max_image (fun a=>toLex (a 1,a 0)) hn
  let D:=P.support.sup (fun a=>a 0)+1
  have bound (a) (aa:a∈P.support):a 0<D:= Nat.lt_succ_of_le (Finset.le_sup (f:=fun a : Fin 2→₀ℕ=>a 0) aa)
  have neq (a:Fin 2→₀ℕ) (eq:a 0=b 0) (e:a 1=b 1):a=b:=by ext i;fin_cases i <;> assumption
  have dom (a) (aa:a∈P.support) (ne:a≠b):
      a 1 ≤ b 1 ∧ a 0+D*a 1 < b 0+D*b 1 := by
    rcases Prod.Lex.toLex_le_toLex.mp (best a aa) with lt|⟨eq,le⟩
    · refine ⟨lt.le,?_⟩
      have hgap:=Nat.mul_le_mul_left D (Nat.succ_le_of_lt lt)
      simp only [Nat.mul_succ] at hgap
      have := bound a aa
      omega
    · change a 1=b 1 at eq
      exact ⟨eq.le,by rw [eq]; exact Nat.add_lt_add_right (lt_of_le_of_ne le (fun ha=>ne (neq a ha eq))) _⟩
  let c:=P.coeff b
  have nz:c≠0:=mem_support_iff.mp hb
  refine ⟨D,sgn3 c,?_⟩
  intro u hu
  let e (a:Fin 2→₀ℕ) (t:ℝ):= t*(a 0:ℝ)+u t*(a 1:ℝ)
  have rate (a) (aa:a∈P.support) (ne:a≠b):
      ∀ᶠ t:ℝ in atTop,e a t-e b t ≤ -t := by
    obtain ⟨le,lt⟩:=dom a aa ne
    have leg:(a 1:ℝ)≤(b 1:ℝ):=by exact_mod_cast le
    have gap:(a 0:ℝ)+(D:ℝ)*(a 1:ℝ)+1≤(b 0:ℝ)+(D:ℝ)*(b 1:ℝ):=by exact_mod_cast lt
    filter_upwards [hu,eventually_ge_atTop (0:ℝ)] with t ht ht0
    dsimp only [e]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr leg),mul_nonneg ht0 (sub_nonneg.mpr gap)]
  have lim:Tendsto (fun t:ℝ=>∑a∈P.support,P.coeff a*Real.exp (e a t-e b t)) atTop (𝓝 c):=by
    have each (a) (aa:a∈P.support):Tendsto (fun t:ℝ=>P.coeff a*Real.exp (e a t-e b t)) atTop (𝓝 (if a=b then c else 0)):=by
      by_cases n:a=b
      · subst a;simp [c]
      · have tend:Tendsto (fun t=>e a t-e b t) atTop atBot:=tendsto_atBot_mono' _ (rate a aa n) tendsto_neg_atTop_atBot
        simpa only [n,ite_false,mul_zero,Function.comp_def] using (Real.tendsto_exp_atBot.comp tend).const_mul (P.coeff a)
    simpa only [Finset.sum_ite_eq',hb,ite_true] using tendsto_finsetSum P.support each
  have calcE (t:ℝ):eval ![Real.exp t, Real.exp (u t)] P=∑a∈P.support,P.coeff a*Real.exp (e a t):=by
    rw [eval_eq']
    apply Finset.sum_congr rfl;intro a _
    congr 1
    rw [Fin.prod_univ_two]
    simp [e,←Real.exp_nat_mul,Real.exp_add,mul_comm]
  have scale (t:ℝ):(∑a∈P.support,P.coeff a*Real.exp (e a t-e b t))=
      eval ![Real.exp t,Real.exp (u t)] P /Real.exp (e b t):=by
    rw [calcE,Finset.sum_div];apply Finset.sum_congr rfl;intro a _;rw [Real.exp_sub,mul_div_assoc]
  rcases lt_or_gt_of_ne nz with neg|pos
  · filter_upwards [lim.eventually_lt_const neg] with t ht
    rw [scale] at ht
    have neg':eval ![Real.exp t,Real.exp (u t)] P<0 := by simpa using (div_lt_iff₀ (Real.exp_pos _)).mp ht
    simp [sgn3,neg,neg']
  · filter_upwards [lim.eventually_const_lt pos] with t ht
    rw [scale] at ht
    have pos':0<eval ![Real.exp t,Real.exp (u t)] P := (div_pos_iff_of_pos_right (Real.exp_pos _)).mp ht
    simp [sgn3,not_lt.mpr pos.le,not_lt.mpr pos'.le,pos.ne',pos'.ne']

/-- Every nonempty upward-closed fibre of a fixed semialgebraic binary
relation is hit by a single polynomial-growth exponent, uniformly at
infinity. No a priori polynomial control of the chosen witnesses. -/
theorem polynomial_cap {S:Set (WeightCone 2)} (semi:semipoly S)
    (cofinal:∀t:ℝ,∀M:ℝ,∃u≥M,![Real.exp t,Real.exp u]∈S) :
    ∃D:ℕ,∀ᶠ t:ℝ in atTop,![Real.exp t,Real.exp ((D:ℝ)*t)]∈S := by
  classical
  obtain ⟨k,P,Q,desc⟩:=semi
  choose d s hs using fun i=>upper_sign (P i)
  let D:=Finset.univ.sup d
  choose v hv mem using fun t=>cofinal t ((D:ℝ)*t)
  have base (i:Fin k):∀ᶠ t:ℝ in atTop,(d i:ℝ)*t≤(D:ℝ)*t:=by
    have di:d i≤D:=Finset.le_sup (Finset.mem_univ i)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast di) ht
  have A:=eventually_all.mpr (fun i=>hs i v ((base i).mono fun t ht=>ht.trans (hv t)))
  have B:=eventually_all.mpr (fun i=>hs i (fun t=>(D:ℝ)*t) (base i))
  refine ⟨D,?_⟩
  filter_upwards [A,B] with t ht hh
  exact (desc _).mpr ((funext hh).symm ▸ (funext ht) ▸ (desc _).mp (mem t))

end EAC.ResultI.StrictCone
end
