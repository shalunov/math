import Bundle16410
import ModelCount16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}}

structure Modulus (M : ZFCModel.{u}) where
  p : M.N
  large : 1 < p

namespace Modulus
variable (P : Modulus M)
theorem pos : 0 < P.p := lt_trans zero_lt_one P.large

theorem divide (n : M.N) : ∃ r : M.N, r < P.p ∧ ∃ a, n=a*P.p+r := by
  refine N.ind (P := fun i => ∃ r : M.N, r < P.p ∧ ∃ a, i=a*P.p+r) (by ev16410) ?_ ?_ n
  · exact ⟨0,P.pos,0,by rw [zero_mul,zero_add]⟩
  rintro i ⟨r,h,a,rfl⟩
  rcases (N.next_le_iff.mpr h).eq_or_lt with e|e
  · exact ⟨0,P.pos,a.next,by rw [N.succM,add_zero,←N.addS,e]⟩
  exact ⟨_,e,a,by rw [N.addS]⟩

theorem rem_unique {r s i j : M.N} (u : r < P.p) (v : s < P.p)
    (e : i*P.p+r=j*P.p+s) : r=s := by
  have aux {a b x y : M.N} (h : x < P.p) (t : a*P.p+x=b*P.p+y) : b ≤ a := by
    apply le_of_not_gt
    intro n
    have q := mul_le_mul_of_nonneg_right (N.next_le_iff.mpr n) P.p.nonneg
    rw [N.succM] at q
    have l := (add_lt_add_iff_left (a*P.p)).mpr h
    exact l.not_ge (q.trans ((N.low _ _).trans_eq t.symm))
  have w := le_antisymm (aux v e.symm) (aux u e)
  subst j; exact add_left_cancel e

structure R (P : Modulus M) where
  n : M.N
  lt : n < P.p

def red (i : M.N) : P.R :=
  ⟨_,(Classical.choose_spec (P.divide i)).1⟩

theorem red_eq (i : M.N) : ∃ a, i = a*P.p+(P.red i).n :=
  (Classical.choose_spec (P.divide i)).2

variable {P}
theorem R.ext {a b : P.R} (e : a.n=b.n) : a=b := by
  cases a; cases b; cases e; rfl
theorem R.eq {a b : P.R} (e : a.n.val=b.n.val) : a=b := R.ext (N.ext e)

theorem R.unred (x : P.R) : P.red x.n = x := by
  obtain ⟨a,h⟩ := P.red_eq x.n
  exact R.ext (P.rem_unique (P.red _).lt x.lt
    (i := a) (j := 0) (by rw [zero_mul,zero_add]; exact h.symm))

theorem multiple (P : Modulus M) (x y : M.N) : P.red (x*P.p+y) = P.red y := by
  obtain ⟨a,h⟩ := P.red_eq (x*P.p+y)
  obtain ⟨b,k⟩ := P.red_eq y
  apply R.ext
  apply P.rem_unique (i := a) (j := x+b) (P.red _).lt (P.red _).lt
  rw [add_mul,add_assoc,←k]; exact h.symm

instance : Zero P.R := ⟨⟨0,P.pos⟩⟩
instance : One P.R := ⟨⟨1,P.large⟩⟩
instance : Add P.R := ⟨fun x y => P.red (x.n+y.n)⟩
theorem red0 (P : Modulus M) : P.red 0 = 0 := (0 : P.R).unred
theorem red1 (P : Modulus M) : P.red 1 = 1 := (1 : P.R).unred
theorem redp (P : Modulus M) : P.red P.p = 0 := by
  have h := P.multiple 1 0
  rwa [one_mul,add_zero,red0] at h

theorem red_add (P : Modulus M) (i j : M.N) : P.red (i+j)=P.red i + P.red j := by
  obtain ⟨a,u⟩ := P.red_eq i
  obtain ⟨b,v⟩ := P.red_eq j
  calc
    P.red (i+j) = P.red ((a+b)*P.p+((P.red i).n+(P.red j).n)) := by
      rw [add_mul,add_add_add_comm,←u,←v]
    _ = _ := P.multiple _ _

def opp (x : P.R) := P.red (Classical.choose (N.gap x.lt.le))
instance : Neg P.R := ⟨opp⟩
theorem aux_neg (x : P.R) : x + -x = 0 := by
  let a := Classical.choose (N.gap x.lt.le)
  have e : P.p = x.n + a := Classical.choose_spec (N.gap x.lt.le)
  have h := P.redp
  rw [e,P.red_add,R.unred] at h
  exact h

theorem plus_comm (x y : P.R) : x+y=y+x := congrArg P.red (add_comm x.n y.n)
theorem plus_zero (x : P.R) : x+0=x := by
  change P.red (x.n+0) = x; rw [add_zero,R.unred]
theorem plus_associative (x y z : P.R) : x+y+z=x+(y+z) := by
  have h := congrArg P.red (add_assoc x.n y.n z.n)
  simp only [red_add,R.unred] at h
  exact h

instance : AddCommGroup P.R where
  add_comm := plus_comm
  add_assoc := plus_associative
  add_zero := plus_zero
  zero_add x := (plus_comm _ _).trans (plus_zero x)
  neg_add_cancel x := (plus_comm _ _).trans (aux_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem distinct (P : Modulus M) : (1 : P.R) ≠ 0 :=
  fun h => (one_ne_zero : (1 : M.N) ≠ 0) (congrArg R.n h)

def times (n : M.N) (x : P.R) := P.red (n*x.n)

theorem tzero (x : P.R) : times 0 x = 0 := by unfold times; rw [zero_mul,red0]
theorem tstep (n : M.N) (x : P.R) : times n.next x = times n x + x := by
  unfold times; rw [N.succM,red_add,R.unred]
theorem tplus (n m : M.N) (x : P.R) : times (n+m) x = times n x + times m x := by
  unfold times; rw [add_mul,red_add]
theorem tperiod (x : P.R) : times P.p x = 0 := by
  unfold times; rw [mul_comm]
  have h := P.multiple x.n 0
  rwa [add_zero,red0] at h

def read (P : Modulus M) (a : M.obj) : P.R := P.red (N.read M a)
@[simp] theorem read_val (x : P.R) : P.read x.n.val = x := by unfold read; rw [N.read_val,R.unred]

end Modulus
end IU16410
