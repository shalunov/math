module
public import PfaffRawRegular14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
variable {d:ℕ} {R : Type} [CommRing R]
def idx (i:Fin d) : Fin (d+2) := i.succ.succ
def up (p:MvPolynomial (Fin d) R) : MvPolynomial (Fin (d+2)) R := rename idx p
def base (z:Space (d+2)) : Space d := fun i=>z (idx i)
def graph (e f:Bool) (a b:Poly d) (x:Space d) : Space (d+2) :=
  Fin.cons (value e (eval x a)) (Fin.cons (value f (eval x b)) x)
theorem base_graph (e f:Bool) (a b:Poly d) (x:Space d) : base (graph e f a b x)=x := rfl
theorem eval_up (p:Poly d) (z:Space (d+2)) : eval z (up p)=eval (base z) p := eval_rename _ _ _
def den (e:Bool) (a:R) := if e then 1 else 1+a^2
def num (e:Bool) (s:R) := if e then s else 1
theorem den_ne (e:Bool) (a:ℝ) : den e a≠0 := by cases e <;> simp [den] <;> positivity
theorem value_deriv (e:Bool) {u:ℝ→ℝ} {v t:ℝ} (h:HasDerivAt u v t) :
    HasDerivAt (fun r=>value e (u r)) (num e (value e (u t))/den e (u t)*v) t := by
  cases e
  · simpa [value,num,den,one_div,Function.comp_def] using (Real.hasDerivAt_arctan _).comp t h
  simpa [value,num,den] using h.exp
theorem poly_smooth (p:Poly d) (k:ℕ) : ContDiff ℝ k (fun x=>eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c=>simpa using (show ContDiff ℝ k (fun _:Space d=>c) from contDiff_const)
  | add p q hp hq=>simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp=>simpa only [map_mul,eval_X,Pi.mul_def] using hp.mul (contDiff_apply ℝ _ i)
theorem value_sm (e:Bool) (a:Poly d) (k:ℕ) : ContDiff ℝ k (fun x=>value e (eval x a)) := by
  cases e
  · exact Real.contDiff_arctan.comp (poly_smooth a k)
  exact Real.contDiff_exp.comp (poly_smooth a k)
theorem graph_sm (e f:Bool) (a b:Poly d) (k:ℕ) : ContDiff ℝ k (graph e f a b) := by
  apply contDiff_pi.mpr;intro i;cases i using Fin.cases with
  | zero=>exact value_sm e a k
  | succ i=>cases i using Fin.cases with
    | zero=>exact value_sm f b k
    | succ i=>exact contDiff_apply ℝ _ i
def energy (e f:Bool) (a b:Poly d) (H:Poly (d+2)) (x:Space d) := eval (graph e f a b x) H
theorem energy_sm (e f:Bool) (a b:Poly d) (H:Poly (d+2)) (k:ℕ) : ContDiff ℝ k (energy e f a b H) :=
  (poly_smooth H k).comp (graph_sm e f a b k)
def vect (e f:Bool) (a b:Poly d) (x v:Space d) : Space (d+2) :=
  Fin.cons (num e (value e (eval x a))/den e (eval x a)*pairing (fun i=>pderiv i a) x v)
    (Fin.cons (num f (value f (eval x b))/den f (eval x b)*pairing (fun i=>pderiv i b) x v) v)
theorem graph_deriv (e f:Bool) (a b:Poly d) {c:ℝ→Space d} {t:ℝ} {v:Space d} (hc:HasDerivAt c v t) :
    HasDerivAt (fun s=>graph e f a b (c s)) (vect e f a b (c t) v) t := by
  apply hasDerivAt_pi.mpr;intro i;cases i using Fin.cases with
  | zero=>exact value_deriv e (poly_deriv a hc)
  | succ i=>cases i using Fin.cases with
    | zero=>exact value_deriv f (poly_deriv b hc)
    | succ i=>exact hasDerivAt_pi.mp hc i
def line (x v:Space d) (t:ℝ) := x+t • v
theorem line0 (x v:Space d) : line x v 0=x := by simp [line]
theorem line_d (x v:Space d) : HasDerivAt (line x v) v 0 := by
  apply hasDerivAt_pi.mpr;intro i
  simpa [line] using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)
def D (e f:Bool) (a b:MvPolynomial (Fin d) R) := den e (up a)*den f (up b)
def jet (e f:Bool) (a b:MvPolynomial (Fin d) R) (H:MvPolynomial (Fin (d+2)) R) (i:Fin d) :=
  D e f a b*pderiv (idx i) H +
  den f (up b)*num e (X 0)*up (pderiv i a)*pderiv 0 H +
  den e (up a)*num f (X (0:Fin (d+1)).succ)*up (pderiv i b)*pderiv (0:Fin (d+1)).succ H
theorem eval_den (p:Poly d) (e:Bool) (x:Space d) : eval x (den e p)=den e (eval x p) := by cases e <;> simp [den]
theorem eval_num (p:Poly d) (e:Bool) (x:Space d) : eval x (num e p)=num e (eval x p) := by cases e <;> simp [num]
theorem eval_D (e f:Bool) (a b:Poly d) (x:Space d) : eval (graph e f a b x) (D e f a b)=den e (eval x a)*den f (eval x b) := by
  rw [D,map_mul,eval_den,eval_den,eval_up,eval_up,base_graph]
theorem pair_basis (q:Fin d→Poly d) (x:Space d) (i:Fin d) : pairing q x (Pi.single i 1)=eval x (q i) := by
  simp [pairing,Pi.single_apply]
theorem gradient (e f:Bool) (a b:Poly d) (H:Poly (d+2)) (x:Space d) (i:Fin d) :
    eval (graph e f a b x) (jet e f a b H i)=eval (graph e f a b x) (D e f a b)*grad (energy e f a b H) x i := by
  let v : Space d := Pi.single i 1
  let c := line x v
  have hd := graph_deriv e f a b (line_d x v)
  have lhs := poly_deriv H hd
  have rhs := (((energy_sm e f a b H 1).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 (line_d x v))
  have same := lhs.unique rhs
  change pairing _ (graph e f a b (line x v 0)) (vect e f a b (line x v 0) v)=fderiv ℝ _ (line x v 0) v at same
  rw [line0] at same
  change _ = _*fderiv ℝ _ x v
  rw [←same]
  unfold jet;rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,eval_D,eval_den,eval_den,eval_num,eval_num,eval_X,eval_X,eval_up,eval_up,eval_up,eval_up,base_graph]
  set y := graph e f a b x
  have v0 : y 0=value e (eval x a) := rfl
  have v1 : y (0:Fin (d+1)).succ=value f (eval x b) := rfl
  rw [v0,v1]
  unfold pairing
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [vect,Fin.cons_zero,Fin.cons_succ]
  simp [v,Pi.single_apply,pairing,idx]
  field_simp [den_ne];ring
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
end
