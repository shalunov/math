module
public import ExactUnary14
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
@[expose] public section
noncomputable section
open Set Function
namespace EAC.ResultI.Count.HP.Local.Real14

/-- Direct differential root counting: uniform, independent of where the roots lie. -/
theorem rolle_size {f g : ℝ→ℝ} {K : ℕ} (h : ∀x,HasDerivAt f (g x) x)
    (hg : Size (fun x => g x=0) K) : Size (fun x => f x=0) (K+1) := by
  classical
  have fin : {x | g x=0}.Finite := by
    by_contra inf
    obtain ⟨s,hs,e⟩ := Set.Infinite.exists_subset_card_eq inf (K+1)
    have := hg s fun _ hb => hs hb
    omega
  intro s hs
  let t := fin.toFinset
  have hc : t.card ≤ K := hg t fun x hx => fin.mem_toFinset.mp hx
  apply (Finset.card_le_of_interleaved (t := t) ?_).trans (Nat.add_le_add_right hc 1)
  intro x hx y hy hlt _
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_zero hlt
    (continuous_iff_continuousAt.mpr fun u => (h u).continuousAt).continuousOn
    ((hs x hx).trans (hs y hy).symm) (fun u _ => h u)
  exact ⟨z,fin.mem_toFinset.mpr e,hz⟩

def expSum {n : ℕ} (c a : Fin n→ℝ) (t : ℝ) := ∑ i,c i*Real.exp (a i*t)

theorem expSum_deriv {n : ℕ} (c a : Fin n→ℝ) (t : ℝ) :
    HasDerivAt (expSum c a) (expSum (fun i => c i*a i) a t) t := by
  unfold expSum
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id t).const_mul (a i)).exp).const_mul (c i)
  simpa [id_eq,mul_assoc,mul_comm,mul_left_comm] using h

/-- A nonidentical real sum of n pure exponentials has at most n−1 roots.
No distinctness, sign, nonzero coefficient, separation or bounded-parameter
hypothesis; degeneracies such as coinciding exponents are included. -/
theorem expSum_zeros (n : ℕ) (c a : Fin n→ℝ) (hne : ∃t,expSum c a t ≠ 0) :
    Size (fun t => expSum c a t=0) (n-1) := by
  classical
  induction n with
  | zero => simp [expSum] at hne
  | succ n ih =>
    let A := fun i : Fin n => a i.succ - a 0
    let C := fun i : Fin n => c i.succ
    let f := fun t => c 0+expSum C A t
    let g := expSum (fun i => C i*A i) A
    have scale (t : ℝ) : expSum c a t = Real.exp (a 0*t)*f t := by
      simp only [expSum,Fin.sum_univ_succ,f,mul_add,Finset.mul_sum,A,C]
      congr 1
      · ring
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm,←Real.exp_add]
      congr 2
      ring
    have eqzero (t : ℝ) : expSum c a t=0 ↔ f t=0 := by simp [scale,Real.exp_ne_zero]
    have hd (t : ℝ) : HasDerivAt f (g t) t := by
      simpa only [f,g,zero_add] using (expSum_deriv C A t).const_add (c 0)
    by_cases e : ∃t,g t≠0
    · have hn : n≠0 := by
        intro en;subst n;simpa [g,expSum] using e
      have D := rolle_size hd (ih _ _ e)
      intro s hs
      exact (D s fun t ht => (eqzero t).mp (hs t ht)).trans (by omega)
    push_neg at e
    obtain ⟨u,hu⟩ := hne
    have bad : f u≠0 := fun h => hu ((eqzero u).mpr h)
    intro s hs
    have hse : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t ht =>
      bad ((is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv.trans (e t)) u t).trans ((eqzero t).mp (hs t ht))))
    simp [hse]

theorem expSum_unary (n : ℕ) (c a : Fin n→ℝ)
    (he : interior {t | expSum c a t=0}=∅) :
    Size (fun t => expSum c a t=0) (n-1) := by
  apply expSum_zeros
  by_contra! h
  have e : {t | expSum c a t=0}=univ := eq_univ_of_forall h
  simp [e] at he
end EAC.ResultI.Count.HP.Local.Real14
end
