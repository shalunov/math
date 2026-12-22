module
public import OpenTowerBase14
@[expose] public section
noncomputable section
open Set Function Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.OpenTower
variable {S A:Type} [CommRing A] (T : OpenTower S A) {n : ℕ}
def anchor (e : Bool) (c : Fin (n+1)→A) := if e then c 0 else c (Fin.last n)
def rest (e : Bool) (c : Fin (n+1)→A) (i : Fin n) := if e then c i.succ else c i.castSucc
def reduction (e : Bool) (h : A) (c : Fin (n+1)→A) (i : Fin n) :=
  let k := anchor e c
  let z := rest e c i
  (k*T.δ e h z - T.δ e h k*z) + k*(i.val+1:A)*c i.succ*T.D h

def prefactor (e : Bool) (h : A) (x : S) (t : ℝ) := if e then T.Y e h x t else 1
theorem prefactor_ne (e) (h : A) (x t) : T.prefactor e h x t≠0 := by
  cases e <;> simp [prefactor,Y,value,Real.exp_ne_zero]

def raw {m : ℕ} (e) (h : A) (c : Fin m→A) (x : S) (t : ℝ) :=
  ∑i, (T.v (T.δ e h (c i)) x t*T.Y e h x t^i.val +
    T.v (c i) x t*i.val*T.Y e h x t^(i.val-1)*T.prefactor e h x t*T.v (T.D h) x t)

theorem raw_deriv {m : ℕ} (e) (h : A) (c : Fin m→A) (x t) (ht:t∈T.dom x) :
    HasDerivAt (T.E e h c x) (T.raw e h c x t/T.v (T.H e h) x t) t := by
  unfold raw E;rw [Finset.sum_div];apply HasDerivAt.fun_sum;intro i _
  convert! (T.derive e h (c i) x t ht).mul ((T.Y_deriv e h x t ht).pow i.val) using 1
  simp only [prefactor,Pi.pow_apply]
  ring

theorem reduced_identity (e) (h : A) (c : Fin (n+1)→A) (x t) :
    T.v (anchor e c) x t*T.raw e h c x t-T.v (T.δ e h (anchor e c)) x t*T.E e h c x t =
      T.prefactor e h x t*T.E e h (T.reduction e h c) x t := by
  let k := anchor e c
  let Y := T.Y e h x t
  let z := T.prefactor e h x t
  let B := fun i : Fin (n+1) => (T.v k x t*T.v (T.δ e h (c i)) x t-T.v (T.δ e h k) x t*T.v (c i) x t)
  let D := fun i : Fin (n+1) => T.v k x t*T.v (c i) x t*i.val*T.v (T.D h) x t
  have shift : T.v k x t*T.raw e h c x t-T.v (T.δ e h k) x t*T.E e h c x t =
      (∑i,B i*Y^i.val)+(∑i,D i*Y^(i.val-1)*z) := by
    unfold raw E
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    dsimp only [B,D,Y,z];ring
  rw [shift]
  have d0 : D 0=0 := by simp [D]
  rw [Fin.sum_univ_succ (fun i => D i*Y^(i.val-1)*z),d0,zero_mul,zero_mul,zero_add]
  cases e with
  | false =>
    have top : B (Fin.last n)=0 := by simp [B,k,anchor,mul_comm]
    rw [Fin.sum_univ_castSucc (fun i => B i*Y^i.val),top,zero_mul,add_zero,←Finset.sum_add_distrib]
    change _=1*_
    rw [one_mul];apply Finset.sum_congr rfl;intro i _
    simp [B,D,k,Y,z,v,reduction,rest,anchor,prefactor];ring
  | true =>
    have bot : B 0=0 := by simp [B,k,anchor,mul_comm]
    rw [Fin.sum_univ_succ (fun i => B i*Y^i.val),bot,zero_mul,zero_add,←Finset.sum_add_distrib]
    unfold E;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    simp [B,D,k,Y,z,v,reduction,rest,anchor,prefactor,pow_succ];ring

theorem divided_deriv (e) (h : A) (c : Fin (n+1)→A) (x t) (ht : t∈T.dom x) (ne : T.v (anchor e c) x t≠0) :
    HasDerivAt (fun v => T.E e h c x v/T.v (anchor e c) x v)
      (T.prefactor e h x t*T.E e h (T.reduction e h c) x t/
      (T.v (T.H e h) x t*(T.v (anchor e c) x t)^2)) t := by
  convert! (T.raw_deriv e h c x t ht).div (T.derive e h (anchor e c) x t ht) ne using 1
  rw [←T.reduced_identity]
  have hd := T.nonzero_H e h x t ht
  field_simp <;> ring

theorem lost_anchor (e) (h : A) (c : Fin (n+1)→A) (x t)
    (z : T.v (anchor e c) x t=0) :
    T.E e h c x t = T.prefactor e h x t*T.E e h (rest e c) x t := by
  cases e with
  | false =>
    unfold E;rw [Fin.sum_univ_castSucc]
    change T.v (c (Fin.last n)) x t=0 at z
    simp [rest,prefactor,z]
  | true =>
    unfold E;rw [Fin.sum_univ_succ]
    change T.v (c 0) x t=0 at z
    simp only [z,zero_mul,zero_add,prefactor,ite_true,rest,Fin.val_succ,pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.OpenTower
end
