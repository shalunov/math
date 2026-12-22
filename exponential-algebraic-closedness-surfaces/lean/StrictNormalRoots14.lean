module
public import StrictOrdinaryThree14
public import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section
noncomputable section
open Set Polynomial Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Normal14
variable {d : ℕ}
abbrev BP (d : ℕ) := MvPolynomial (Fin d) ℂ
def spec (p : Polynomial (BP d)) (x : Vec d) := p.map (MvPolynomial.eval x)

theorem norm_eval_roots (p : Polynomial ℂ) (hm : p.Monic) (a : ℂ) :
    ‖p.eval a‖ = (p.roots.map (fun b => ‖a-b‖)).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm]
  suffices ∀ s : Multiset ℂ, ‖(s.map (a-·)).prod‖=(s.map (fun b=>‖a-b‖)).prod from this _
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [norm_mul,ih]

theorem near_root_of_small (p : Polynomial ℂ) (hm : p.Monic) (a : ℂ) {ε : ℝ}
    (hε : 0<ε) (small : ‖p.eval a‖ < ε^p.natDegree) :
    ∃ b, p.eval b=0 ∧ dist a b<ε := by
  by_contra! h
  have low (b : ℂ) (hb : b∈p.roots) : ε ≤ ‖a-b‖ :=
    by simpa only [dist_eq_norm] using h b ((mem_roots hm.ne_zero).mp hb)
  have lower := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => ε) (fun b => ‖a-b‖)
    (s := p.roots) (fun _ _ => hε.le) low
  rw [Multiset.map_const',Multiset.prod_replicate,← (IsAlgClosed.splits p).natDegree_eq_card_roots,← norm_eval_roots p hm] at lower
  exact small.not_ge lower

theorem spec_eval_cont (p : Polynomial (BP d)) (b : ℂ) :
    Continuous (fun x : Vec d => (spec p x).eval b) := by
  have e : (fun x : Vec d => (spec p x).eval b) =
      fun x => MvPolynomial.eval x (p.eval (MvPolynomial.C b)) := by
    funext x
    rw [show (spec p x).eval b = (p.map (MvPolynomial.eval x)).eval ((MvPolynomial.eval x) (MvPolynomial.C b)) by simp [spec],Polynomial.eval_map_apply]
  rw [e]
  exact continuous_iff_continuousAt.mpr (fun x => (StrictCone.polynomial_analytic _ x).continuousAt)

theorem roots_near_specialization (p : Polynomial (BP d)) (hm : p.Monic) (u : Vec d) (b : ℂ)
    (root : (spec p u).eval b=0) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ v in 𝓝 u, ∃ c, (spec p v).eval c=0 ∧ dist b c<ε := by
  have ct := (spec_eval_cont p b).continuousAt (x := u) |>.norm
  have small : ∀ᶠ v in 𝓝 u, ‖(spec p v).eval b‖ < ε^p.natDegree :=
    ct.eventually_lt_const (by change ‖(spec p u).eval b‖ < _; rw [root,norm_zero]; positivity)
  filter_upwards [small] with v hv
  apply near_root_of_small _ (hm.map _) b pos
  rw [hm.natDegree_map]; exact hv

/-- Uniform local bound on every root, including roots over branch points. -/
theorem roots_locally_bounded (p : Polynomial (BP d)) (hm : p.Monic) (u : Vec d) :
    ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ b, (spec p v).eval b=0 → ‖b‖ ≤ C := by
  let b (j : ℕ) := ‖MvPolynomial.eval u (p.coeff j)‖₊ + 1
  let D := Finset.range p.natDegree
  let M := D.sup b
  have close (j : D) : ∀ᶠ v in 𝓝 u, ‖MvPolynomial.eval v (p.coeff j)‖₊ ≤ b j :=
    ((StrictCone.polynomial_analytic (p.coeff j) u).continuousAt |>.nnnorm).eventually_le_const (by simp [b])
  refine ⟨((M+1 : NNReal) : ℝ),?_⟩
  filter_upwards [eventually_all.mpr close] with v hv x hx
  let q := spec p v
  have mon : q.Monic := hm.map _
  have deg : q.natDegree=p.natDegree := hm.natDegree_map _
  have bound : q.cauchyBound ≤ M+1 := by
    unfold Polynomial.cauchyBound
    rw [deg,mon.leadingCoeff,nnnorm_one,div_one]
    apply add_le_add_left
    apply Finset.sup_le
    intro j hj
    change ‖(p.map (MvPolynomial.eval v)).coeff j‖₊ ≤ M
    rw [Polynomial.coeff_map]
    exact (hv ⟨j,hj⟩).trans (Finset.le_sup hj)
  have fine : ‖x‖₊ < q.cauchyBound := Polynomial.IsRoot.norm_lt_cauchyBound mon.ne_zero hx
  exact_mod_cast fine.le.trans bound

end EAC.ResultI.Normal14
end
