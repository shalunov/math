import LowerIdeal824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree.Lower
open Syntax Run
universe u v
variable {M : Sets.{u}} (h : ZF M) (s : Nat → M.obj)

def coneF (w z o d : Nat) (test : Formula) :=
  someQ (both (mapGraph 0 (w+1) (d+1))
    (.all (.imp (mapGraph 0 (w+2) (d+2)) (.imp (tleF (w+2) (z+2) (o+2) (d+2) 1 0) test))))

def sectionsF (w z o d p : Nat) : Formula :=
  .all (.imp (mapGraph 0 (w+1) (d+1))
    (coneF (w+1) (z+1) (o+1) (d+1) (memberF (w+3) (z+3) (o+3) (d+3) (p+3) 0 2)))

def diagonalF (w z o d p : Nat) :=
  coneF w z o d (memberF (w+2) (z+2) (o+2) (d+2) (p+2) 0 0)

def idealsF (w z o d p : Nat) : Formula :=
  .all (.imp (mapGraph 0 (w+1) (d+1)) (idealF (w+1) (z+1) (o+1) (d+1) (p+1) 0))

def clauseF (w z o d : Nat) : Formula :=
  .all (.imp (validF (w+1) (z+1) (o+1) (d+1) 0)
    (.imp (idealsF (w+1) (z+1) (o+1) (d+1) 0)
      (.imp (sectionsF (w+1) (z+1) (o+1) (d+1) 0) (diagonalF (w+1) (z+1) (o+1) (d+1) 0))))

variable (w z o d : Nat)
variable (a : s w = M.omega) (b : s z = M.empty) (c : s o = M.one) (e : s d = M.two)
include h a b c e

theorem cone_ok (test : Formula) (P : M.obj → Prop)
    (v : ∀ y x, real M x → (test.holds M.mem (push x (push y s)) ↔ P x)) :
    (coneF w z o d test).holds M.mem s ↔ cone M P := by
  simp only [coneF,some_ok,both_ok,mapGraph_ok h,all_ok,imp_ok,push,a,e]
  apply exists_congr
  intro y
  refine and_congr_right fun ry => forall_congr' fun x => imp_congr_right fun rx => ?_
  exact imp_congr (tle_ok h (push x (push y s)) (w+2) (z+2) (o+2) (d+2) 1 0 a b c e ry rx)
    (v y x rx)

variable (p : Nat) (rp : real M (s p))
include rp

theorem sections_ok : (sectionsF w z o d p).holds M.mem s ↔
    ∀ r, real M r → cone M (fun x => I M (s p) x r) := by
  simp only [sectionsF,all_ok,imp_ok,mapGraph_ok h,push,a,e]
  refine forall_congr' fun r => imp_congr_right fun rr => ?_
  exact cone_ok h (push r s) (w+1) (z+1) (o+1) (d+1) a b c e _ _ fun y x rx =>
    member_ok h (push x (push y (push r s))) (w+3) (z+3) (o+3) (d+3) (p+3) 0 2 a b c e rp rx rr

theorem diagonal_ok : (diagonalF w z o d p).holds M.mem s ↔
    cone M (fun x => I M (s p) x x) :=
  cone_ok h s w z o d a b c e _ _ fun y x rx =>
    member_ok h (push x (push y s)) (w+2) (z+2) (o+2) (d+2) (p+2) 0 0 a b c e rp rx rx

theorem ideals_ok : (idealsF w z o d p).holds M.mem s ↔
    ∀ x, real M x → ideal M (s p) x := by
  simp only [idealsF,all_ok,imp_ok,mapGraph_ok h,push,a,e]
  exact forall_congr' fun x => imp_congr_right fun rx =>
    ideal_ok h (push x s) (w+1) (z+1) (o+1) (d+1) (p+1) 0 a b c e rp rx

end Brief824.Degree.Lower
