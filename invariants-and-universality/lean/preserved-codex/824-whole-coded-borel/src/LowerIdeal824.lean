import LowerEval824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree.Lower
open Syntax Run
universe u v
variable {M : Sets.{u}} (h : ZF M) (s : Nat → M.obj)

def inhabitedF (w z o d p x : Nat) :=
  someQ (both (mapGraph 0 (w+1) (d+1)) (memberF (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0))

def downwardF (w z o d p x : Nat) : Formula :=
  .all (.all (.imp (mapGraph 1 (w+2) (d+2)) (.imp (mapGraph 0 (w+2) (d+2))
    (.imp (tleF (w+2) (z+2) (o+2) (d+2) 1 0)
      (.imp (memberF (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 0)
        (memberF (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 1))))))

def upperF (w z o d p x r t : Nat) : Formula :=
  someQ (both (mapGraph 0 (w+1) (d+1))
    (both (memberF (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0)
      (both (tleF (w+1) (z+1) (o+1) (d+1) (r+1) 0)
        (tleF (w+1) (z+1) (o+1) (d+1) (t+1) 0))))

def directedF (w z o d p x : Nat) : Formula :=
  .all (.all (.imp (mapGraph 1 (w+2) (d+2)) (.imp (mapGraph 0 (w+2) (d+2))
    (.imp (memberF (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 1)
      (.imp (memberF (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 0)
        (upperF (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 1 0))))))

def idealF (w z o d p x : Nat) := both (inhabitedF w z o d p x)
  (both (downwardF w z o d p x) (directedF w z o d p x))

variable (w z o d p x : Nat)
variable (a : s w = M.omega) (b : s z = M.empty) (c : s o = M.one) (e : s d = M.two)
variable (rp : real M (s p)) (rx : real M (s x))
include h a b c e rp rx

theorem inhabited_ok : (inhabitedF w z o d p x).holds M.mem s ↔
    ∃ r, real M r ∧ I M (s p) (s x) r := by
  rw [inhabitedF,some_ok]
  apply exists_congr
  intro r
  rw [both_ok,mapGraph_ok h]
  simp only [push,a,e]
  exact and_congr_right fun rr =>
    member_ok h (push r s) (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0 a b c e rp rx rr

theorem downward_ok : (downwardF w z o d p x).holds M.mem s ↔
    ∀ r t, real M r → real M t → tle M r t → I M (s p) (s x) t → I M (s p) (s x) r := by
  simp only [downwardF,all_ok,imp_ok,mapGraph_ok h,push,a,e]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro t
  refine imp_congr_right fun rr => imp_congr_right fun rt => ?_
  let v := push t (push r s)
  exact imp_congr (tle_ok h v (w+2) (z+2) (o+2) (d+2) 1 0 a b c e rr rt)
    (imp_congr (member_ok h v (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 0 a b c e rp rx rt)
      (member_ok h v (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 1 a b c e rp rx rr))

theorem upper_ok (r t : Nat) (rr : real M (s r)) (rt : real M (s t)) :
    (upperF w z o d p x r t).holds M.mem s ↔
      ∃ y, real M y ∧ I M (s p) (s x) y ∧ tle M (s r) y ∧ tle M (s t) y := by
  simp only [upperF,some_ok,both_ok,mapGraph_ok h,push,a,e]
  apply exists_congr
  intro y
  refine and_congr_right fun ry => ?_
  let v := push y s
  exact and_congr (member_ok h v (w+1) (z+1) (o+1) (d+1) (p+1) (x+1) 0 a b c e rp rx ry)
    (and_congr (tle_ok h v (w+1) (z+1) (o+1) (d+1) (r+1) 0 a b c e rr ry)
      (tle_ok h v (w+1) (z+1) (o+1) (d+1) (t+1) 0 a b c e rt ry))

theorem directed_ok : (directedF w z o d p x).holds M.mem s ↔
    ∀ r t, real M r → real M t → I M (s p) (s x) r → I M (s p) (s x) t →
      ∃ y, real M y ∧ I M (s p) (s x) y ∧ tle M r y ∧ tle M t y := by
  simp only [directedF,all_ok,imp_ok,mapGraph_ok h,push,a,e]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro t
  refine imp_congr_right fun rr => imp_congr_right fun rt => ?_
  let v := push t (push r s)
  exact imp_congr (member_ok h v (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 1 a b c e rp rx rr)
    (imp_congr (member_ok h v (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) 0 a b c e rp rx rt)
      (upper_ok h v (w+2) (z+2) (o+2) (d+2) (p+2) (x+2) a b c e rp rx 1 0 rr rt))

theorem ideal_ok : (idealF w z o d p x).holds M.mem s ↔ ideal M (s p) (s x) := by
  simp only [idealF,both_ok,inhabited_ok h s w z o d p x a b c e rp rx,
    downward_ok h s w z o d p x a b c e rp rx,directed_ok h s w z o d p x a b c e rp rx]
  rfl

end Brief824.Degree.Lower
