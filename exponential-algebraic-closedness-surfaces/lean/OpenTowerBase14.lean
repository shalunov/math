module
public import IntervalRolle14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
/-- A real analytic scalar coefficient bank with a shared nowhere-zero
derivative denominator and a uniform finite zero count for each named format. -/
structure OpenTower (S A : Type) [CommRing A] where
  ev : S→ℝ→A→+*ℝ
  den : A
  D : A→A
  dom : S→Set ℝ
  isOpen : ∀x,IsOpen (dom x)
  convex : ∀x,Convex ℝ (dom x)
  nonzero : ∀x t,t∈dom x→ev x t den≠0
  analytic : ∀p x,AnalyticOnNhd ℝ (fun t => ev x t p) (dom x)
  deriv : ∀p x t,t∈dom x→HasDerivAt (fun u => ev x u p) (ev x t (D p)/ev x t den) t
  uniform : ∀p,∃K,∀x,(∃t∈dom x,ev x t p≠0)→Size (fun t => t∈dom x ∧ ev x t p=0) K

namespace OpenTower
variable {S A : Type} [CommRing A]

def ofGlobal (T : Tower S A) : OpenTower S A where
  ev := T.ev
  D := T.D
  den := T.den
  dom := fun _=>univ
  isOpen _ := isOpen_univ
  convex _ := convex_univ
  nonzero x t _ := T.nonzero x t
  analytic := T.analytic
  deriv p x t _ := T.deriv p x t
  uniform p := by simpa only [mem_univ,true_and,exists_const] using T.uniform p

/-- Restrict to arbitrary varying open subintervals, possibly with new
endpoint parameters. Previously proved uniform constants do not change. -/
def restrict (T : OpenTower S A) {U : Type} (ρ : U→S) (I : U→Set ℝ)
    (io : ∀u,IsOpen (I u)) (cv : ∀u,Convex ℝ (I u)) (sub : ∀u,I u ⊆ T.dom (ρ u)) :
    OpenTower U A where
  ev u := T.ev (ρ u)
  dom := I
  D := T.D
  den := T.den
  isOpen := io
  convex := cv
  nonzero u t ht := T.nonzero _ _ (sub u ht)
  analytic p u t ht := T.analytic p _ _ (sub u ht)
  deriv p u t ht := T.deriv p _ _ (sub u ht)
  uniform p := by
    obtain ⟨K,hK⟩:=T.uniform p
    exact ⟨K,fun u ⟨t,ht,hn⟩ s hs=>hK _ ⟨t,sub u ht,hn⟩ s (fun y hy=>⟨sub u (hs y hy).1,(hs y hy).2⟩)⟩

variable (T : OpenTower S A)
def v (p : A) (x : S) (t : ℝ) := T.ev x t p
def Y (e : Bool) (h : A) (x : S) (t : ℝ) := value e (T.v h x t)
def δ (e : Bool) (h p : A) := if e then T.D p else T.D p*(1+h^2)
def H (e : Bool) (h : A) := if e then T.den else T.den*(1+h^2)

theorem nonzero_H (e) (h : A) (x t) (ht : t∈T.dom x) : T.v (T.H e h) x t≠0 := by
  cases e
  · simp only [H,v,Bool.false_eq_true,ite_false,map_mul,map_add,map_one,map_pow]
    exact mul_ne_zero (T.nonzero x t ht) (by positivity)
  exact T.nonzero x t ht

theorem derive (e) (h p : A) (x t) (ht : t∈T.dom x) :
    HasDerivAt (fun u => T.v p x u) (T.v (T.δ e h p) x t/T.v (T.H e h) x t) t := by
  cases e
  · convert! T.deriv p x t ht using 1
    simp only [δ,H,v,Bool.false_eq_true,ite_false,map_mul,map_add,map_pow,map_one]
    field_simp
  exact T.deriv p x t ht

theorem Y_analytic (e) (h : A) (x : S) : AnalyticOnNhd ℝ (T.Y e h x) (T.dom x) := by
  intro t ht
  cases e
  · exact (atan_analytic _).comp (T.analytic h x t ht)
  exact (T.analytic h x t ht).rexp

theorem Y_deriv (e) (h : A) (x t) (ht : t∈T.dom x) :
    HasDerivAt (T.Y e h x) ((if e then T.Y e h x t else 1)*T.v (T.D h) x t/T.v (T.H e h) x t) t := by
  cases e
  · convert! (Real.hasDerivAt_arctan _).comp t (T.deriv h x t ht) using 1
    simp only [H,v,Bool.false_eq_true,ite_false,map_mul,map_pow,map_add,map_one,one_mul]; field_simp
  convert! (T.deriv h x t ht).exp using 1
  dsimp [H,v,Y,value];ring

def E {n : ℕ} (e) (h : A) (c : Fin n→A) (x : S) (t : ℝ) := ∑i,T.v (c i) x t*(T.Y e h x t)^i.val

theorem E_analytic {n : ℕ} (e) (h : A) (c : Fin n→A) (x : S) : AnalyticOnNhd ℝ (T.E e h c x) (T.dom x) := by
  intro t ht
  unfold E;apply Finset.analyticAt_fun_sum
  exact fun i _ => (T.analytic (c i) x t ht).mul ((T.Y_analytic e h x t ht).pow _)

def extendEv (e : Bool) (h : A) (x : S) (t : ℝ) : A[X]→+*ℝ := eval₂RingHom (T.ev x t) (T.Y e h x t)
def coeffs (p : A[X]) (i : Fin (p.natDegree+1)) := p.coeff i

theorem expand (e) (h : A) (p : A[X]) (x : S) :
    (fun t => T.extendEv e h x t p) = T.E e h (coeffs p) x := by
  funext t
  unfold extendEv E coeffs v
  simp only [coe_eval₂RingHom,eval₂_eq_sum_range,←Fin.sum_univ_eq_sum_range]

theorem polyD (e) (h : A) (p : A[X]) : ∃q : A[X],∀ x t,t∈T.dom x→
    HasDerivAt (fun u => T.extendEv e h x u p)
      (T.extendEv e h x t q/T.v (T.H e h) x t) t := by
  induction p using Polynomial.induction_on' with
  | add p q pr qr =>
    obtain ⟨p',hp⟩ := pr;obtain ⟨q',hq⟩ := qr
    exact ⟨p'+q',fun x t ht => by convert! (hp x t ht).add (hq x t ht) using 1 <;> simp [map_add,add_div,Pi.add_def]⟩
  | monomial n a =>
    let g : A[X] := if e then X else 1
    refine ⟨Polynomial.monomial n (T.δ e h a) + C a * (n:A[X]) * X^(n-1) * g * C (T.D h),fun x t ht => ?_⟩
    have hg : T.extendEv e h x t g=(if e then T.Y e h x t else 1) := by cases e <;> simp [extendEv,g]
    have eq (u) : T.extendEv e h x u (Polynomial.monomial n a)=T.v a x u*T.Y e h x u^n := by simp [extendEv,v]
    simp only [eq]
    convert! (T.derive e h a x t ht).mul ((T.Y_deriv e h x t ht).pow n) using 1
    dsimp only [extendEv] at hg ⊢
    simp only [map_add,map_mul,map_natCast,map_pow,coe_eval₂RingHom,eval₂_monomial,eval₂_C,eval₂_X,hg]
    change _=T.v (T.δ e h a) x t / T.v (T.H e h) x t * T.Y e h x t ^ n +
      T.v a x t * (n * T.Y e h x t ^ (n-1) * (_ * T.v (T.D h) x t /T.v (T.H e h) x t))
    dsimp only [v] at *;ring
end OpenTower
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
