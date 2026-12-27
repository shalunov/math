import InternalResidue16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {X : Type u} {C : M.Ctx X}
  {f g : X → P.R}

def DR (C : M.Ctx X) (f : X → P.R) : Prop := DN C (fun x => (f x).n)

theorem DR.nat (a : DR C f) : DN C (fun x => (f x).n) := a
theorem DR.up (a : DR C f) : DR (bindC C) (fun x => f x.1) := DN.up a
theorem DR.const (C : M.Ctx X) (x : P.R) : DR C (fun _ => x) := DN.const _ _
theorem DR.red {i : X → M.N} (a : DN C i) :
    DR C (fun x => P.red (i x)) := by
  apply DF.graph
  have h : DP (bindC C) (fun x => ∃ n m : M.N, x.2=n.val ∧ n<P.p ∧
      i x.1=m*P.p+n) := by
    have di := a.up.up.up
    ev16410
  apply h.congr
  intro x
  obtain ⟨b,k⟩ := P.red_eq (i x.1)
  constructor
  · rintro ⟨n,m,e,q,t⟩
    exact e.trans (congrArg N.val (P.rem_unique q (P.red _).lt (t.symm.trans k)))
  · exact fun t => ⟨_,_,t,(P.red _).lt,k⟩

theorem DR.read {i : X → M.obj} (a : DF C i) : DR C (fun x => P.read (i x)) :=
  DR.red (DN.read a)

theorem DR.add (a : DR C f) (b : DR C g) : DR C (fun x => f x+g x) :=
  DR.red (DN.add (DR.nat a) (DR.nat b))

theorem DR.times {i : X → M.N} (a : DN C i) (b : DR C g) :
    DR C (fun x => Modulus.times (i x) (g x)) := DR.red (a.mul b.nat)

theorem DR.eq (a : DR C f) (b : DR C g) : DP C (fun x => f x=g x) :=
  (DP.eqN a.nat b.nat).congr fun _ => ⟨R.ext,congrArg R.n⟩

theorem DR.neg (a : DR C f) : DR C (fun x => - f x) := by
  apply DF.graph
  have h : DP (bindC C) (fun x => M.mem x.2 P.p.val ∧ P.read x.2+f x.1=0) :=
    (DP.mem (DF.here _) (DF.const _ _)).both
    (DR.eq (DR.add (DR.read (DF.here _)) a.up) (DR.const _ 0))
  apply h.congr
  intro x
  constructor
  · rintro ⟨m,e⟩
    have t : P.read x.2 = R.mk ⟨x.2,M.omega_ord.1 _ P.p.nat _ m⟩ m :=
      read_val (P := P) ⟨⟨x.2,M.omega_ord.1 _ P.p.nat _ m⟩,m⟩
    rw [t] at e
    exact congrArg (fun y : P.R => y.n.val) (eq_neg_of_add_eq_zero_left e)
  · intro e
    change x.2=(-f x.1).n.val at e
    rw [e,read_val,neg_add_cancel]
    exact ⟨(-f x.1).lt,rfl⟩

theorem DR.all {Q : X → P.R → Prop}
    (a : DP (bindC C) (fun x => Q x.1 (P.read x.2))) :
    DP C (fun x => ∀ n, Q x n) :=
  (DP.every (R := fun x y => Q x (P.read y)) a).congr fun _ =>
    ⟨fun g n => read_val n ▸ g n.n.val,fun g _ => g _⟩
theorem DR.ex {Q : X → P.R → Prop}
    (a : DP (bindC C) (fun x => Q x.1 (P.read x.2))) :
    DP C (fun x => ∃ n, Q x n) :=
  (DP.some (R := fun x y => Q x (P.read y)) a).congr fun _ =>
    ⟨fun ⟨_,e⟩ => ⟨_,e⟩,fun ⟨n,e⟩ => ⟨n.n.val,(read_val n).symm ▸ e⟩⟩
macro "res16410" : tactic => `(tactic|
  with_reducible repeat first | apply DR.nat
                              | apply DR.const
                              | apply DR.red
                              | apply DR.read
                              | apply DR.add
                              | apply DR.times
                              | apply DR.eq
                              | apply DR.neg
                              | apply DR.all
                              | apply DR.ex
                              | apply DF.ev
                              | apply DP.sub
                              | apply DP.inj
                              | assumption
                              | apply DP.eqN
                              | apply DP.ltN
                              | apply DP.leN
                              | apply DP.allN
                              | apply DP.exN
                              | apply DN.const
                              | apply DN.read
                              | apply DN.next
                              | apply DN.up
                              | apply DF.valN
                              | apply DP.mem
                              | apply DP.eq
                              | apply DP.atPair
                              | apply DP.equi
                              | apply DP.graph
                              | apply DP.product
                              | apply DP.both
                              | apply DP.either
                              | apply DP.iff
                              | apply DP.neg
                              | apply DP.imp
                              | apply DP.some
                              | apply DP.every
                              | apply DF.here
                              | apply DF.input
                              | apply DF.const
                              | apply DF.up
                              | apply DF.ordered
                              | apply DF.pair
                              | apply DF.succ
                              | apply DN.add
                              | apply DN.mul
                              | apply DF.here1
                              | apply DF.input1
                              | apply DF.here2
                              | apply DF.input2
                              | apply DF.here3
                              | apply DF.input3
                              | apply DF.here4
                              | apply DF.input4
                              | apply DF.here5
                              | apply DF.input5
                              | apply DF.here6
                              | apply DF.input6
                              | apply DF.here7
                              | apply DF.input7
                              | apply DF.here8
                              | apply DF.input8
                              | apply DF.here9
                              | apply DF.input9)

namespace Modulus
theorem t_add (i : M.N) (x y : P.R) : times i (x+y) = times i x+times i y := by
  refine N.ind (P := fun n => times n (x+y) = times n x+times n y) (by res16410) ?_ ?_ i
  · rw [tzero,tzero,tzero,add_zero]
  · intro j h
    rw [tstep,tstep,tstep,h,add_add_add_comm]
theorem t_neg (i : M.N) (x : P.R) : times i (-x) = -times i x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← t_add,neg_add_cancel]
  change P.red (i*0) = 0
  rw [mul_zero,red0]
theorem t_mul (i j : M.N) (x : P.R) : times (i*j) x = times i (times j x) := by
  refine N.ind (P := fun n => times (n*j) x = times n (times j x)) (by res16410) ?_ ?_ i
  · rw [zero_mul,tzero,tzero]
  · intro n ih; rw [N.succM,tplus,tstep,ih]
theorem t_one (x : P.R) : times 1 x = x := by unfold times; rw [one_mul,R.unred]
theorem t_red (i : M.N) (x : P.R) : times (P.red i).n x = times i x := by
  obtain ⟨a,t⟩ := P.red_eq i
  calc
    _ = times (a*P.p+(P.red i).n) x := by
      rw [tplus,t_mul,tperiod]
      have z : times a (0 : P.R) = 0 := by
        change P.red (a*0)=0; rw [mul_zero,red0]
      rw [z,zero_add]
    _ = _ := congrArg (fun n => times n x) t.symm

theorem scalar_add (u v x : P.R) :
    times (u+v).n x = times u.n x + times v.n x :=
  (t_red (u.n+v.n) x).trans (tplus _ _ _)
theorem scalar_neg (u x : P.R) : times (-u).n x = -times u.n x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←scalar_add,neg_add_cancel]
  exact tzero _
end Modulus
end IU16410
