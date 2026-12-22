module
public import PfaffUnary14
public import ExpZeros14
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff

def value (e : Bool) := if e then Real.exp else Real.arctan
/-- First integrals of two nonsingular polynomial 1-forms (after subtracting the graph level). -/
def level (e : Bool) (x y : ℝ) := if e then y*Real.exp (-x)-1 else y-Real.arctan x
def form (e : Bool) (x y dx dy : ℝ) := if e then dy-y*dx else (1+x^2)*dy-dx
def scale (e : Bool) (x : ℝ) := if e then Real.exp (-x) else (1+x^2)⁻¹

theorem level_zero (e : Bool) (x y : ℝ) : level e x y=0 ↔ y=value e x := by
  cases e
  · simp [level,value,sub_eq_zero]
  simp [level,value,Real.exp_neg,sub_eq_zero,mul_inv_eq_iff_eq_mul₀ (Real.exp_ne_zero _)]

theorem scale_ne (e : Bool) (x : ℝ) : scale e x≠0 := by cases e <;> simp [scale] <;> positivity

theorem level_deriv (e : Bool) {x y : ℝ→ℝ} {dx dy t : ℝ} (hx : HasDerivAt x dx t)
    (hy : HasDerivAt y dy t) :
    HasDerivAt (fun u => level e (x u) (y u)) (scale e (x t)*form e (x t) (y t) dx dy) t := by
  cases e
  · dsimp [level,scale,form]
    convert! hy.sub ((Real.hasDerivAt_arctan (x t)).comp t hx) using 1
    field_simp
  dsimp [level,scale,form]
  convert! (hy.mul hx.neg.exp).sub_const 1 using 1
  simp only [Pi.neg_apply];ring

/-- Rolle-leaf property for *all* C1 paths, not only polynomial or parametrized
graph paths: if two endpoints lie on one leaf, the inside tangent annihilates its
polynomial differential form somewhere. -/
theorem rolle_leaf (e : Bool) {x y dx dy : ℝ→ℝ} {a b:ℝ} (hab : a<b)
    (hx : ∀t,HasDerivAt x (dx t) t) (hy : ∀t,HasDerivAt y (dy t) t)
    (ha : y a=value e (x a)) (hb : y b=value e (x b)) :
    ∃t∈Ioo a b,form e (x t) (y t) (dx t) (dy t)=0 := by
  let f := fun t => level e (x t) (y t)
  have hd (t) := level_deriv e (hx t) (hy t)
  have eq : f a=f b := ((level_zero e _ _).mpr ha).trans ((level_zero e _ _).mpr hb).symm
  obtain ⟨t,ht,hz⟩ := exists_hasDerivAt_eq_zero (f := f) hab
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn eq (fun t _ => hd t)
  exact ⟨t,ht,(mul_eq_zero.mp hz).resolve_left (scale_ne e _)⟩

def tangency (e : Bool) (p q : ℝ[X]) : ℝ[X] :=
  if e then q.derivative-q*p.derivative else (1+p^2)*q.derivative-p.derivative

theorem tangent_eval (e : Bool) (p q : ℝ[X]) (t : ℝ) :
    (tangency e p q).eval t=form e (p.eval t) (q.eval t) (p.derivative.eval t) (q.derivative.eval t) := by
  cases e <;> simp [tangency,form]

theorem poly_size (p : ℝ[X]) (hn : p≠0) : Size (fun t => p.eval t=0) p.natDegree := by
  intro s hs
  have sub : s ⊆ p.roots.toFinset := fun t ht =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hs t ht))
  exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans p.card_roots')

theorem tangent_degree (e : Bool) (p q : ℝ[X]) {d : ℕ} (hp : p.natDegree≤d) (hq : q.natDegree≤d) :
    (tangency e p q).natDegree ≤ (if e then 2*d else 3*d) := by
  have hpd := natDegree_derivative_le p
  have hqd := natDegree_derivative_le q
  cases e
  · simp only [tangency,Bool.false_eq_true,ite_false]
    apply natDegree_sub_le _ _ |>.trans
    apply max_le
    · apply natDegree_mul_le.trans
      have hpow : (p^2).natDegree ≤ 2*d := (natDegree_pow_le).trans (by omega)
      have hone : (1+p^2).natDegree ≤ 2*d := (natDegree_add_le _ _).trans (by simpa using hp)
      omega
    omega
  simp only [tangency,ite_true]
  apply natDegree_sub_le _ _ |>.trans
  apply max_le
  · omega
  apply natDegree_mul_le.trans
  omega

/-- Uniform primitive Pfaffian-fibre theorem with arbitrary real coefficients:
a real polynomial path of coordinate degrees ≤d crosses the graph of exp at
most 2d+1 times, or the graph of arctan at most 3d+1 times, unless it lies on it. -/
theorem polynomial_crossings (e : Bool) (d : ℕ) (p q : ℝ[X]) (hp : p.natDegree≤d)
    (hq : q.natDegree≤d) (nongraph : ∃t,q.eval t≠value e (p.eval t)) :
    Size (fun t => q.eval t=value e (p.eval t)) ((if e then 2*d else 3*d)+1) := by
  let R := tangency e p q
  let f := fun t => level e (p.eval t) (q.eval t)
  have hd (t : ℝ) : HasDerivAt f (scale e (p.eval t)*R.eval t) t := by
    simpa only [f,R,tangent_eval] using level_deriv e (p.hasDerivAt t) (q.hasDerivAt t)
  by_cases he : R=0
  · obtain ⟨t,ht⟩ := nongraph
    have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv.trans (by simp [he]))
    intro s hs
    have em : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
      ht ((level_zero e _ _).mp ((hc t u).trans ((level_zero e _ _).mpr (hs u hu))))
    simp [em]
  have lim : Size (fun t => scale e (p.eval t)*R.eval t=0) R.natDegree :=
    fun s hs => poly_size R he s (fun t ht => (mul_eq_zero.mp (hs t ht)).resolve_left (scale_ne e _))
  intro s hs
  exact (rolle_size hd lim s (fun t ht => (level_zero e _ _).mpr (hs t ht))).trans
    (Nat.add_le_add_right (tangent_degree e p q hp hq) 1)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
