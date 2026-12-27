import Degree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree.Lower
open Syntax Run
universe u v
variable {M : Sets.{u}} (h : ZF M) (s : Nat → M.obj)

def tablesF (w l op reg yes no : Nat) :=
  both (.mem l w) (both (mapGraph op l w) (both (mapGraph reg l w)
    (both (mapGraph yes l w) (mapGraph no l w))))

def computesF (w z o d x y l op reg yes no : Nat) :=
  both (tablesF w l op reg yes no) (.all (.imp (.mem 0 (w+1))
    (Run.F.allSteps (w+1) (z+1) (o+1) (d+1) (x+1) (y+1) 0 (w+1)
      (l+1) (op+1) (reg+1) (yes+1) (no+1))))

def tleF (w z o d x y : Nat) :=
  someQ (someQ (someQ (someQ (someQ
    (computesF (w+5) (z+5) (o+5) (d+5) (x+5) (y+5) 4 3 2 1 0)))))

include h

theorem tables_ok (w l op reg yes no : Nat) (a : s w = M.omega) :
    (tablesF w l op reg yes no).holds M.mem s ↔
      Oracle.tables M (s l) (s op) (s reg) (s yes) (s no) := by
  simp only [tablesF,Oracle.tables,nat,both_ok,mem_ok,mapGraph_ok h,a]

theorem stopped_omega {q : Program M} (pr : program q) (x y n : M.obj) :
    stopped q x y n M.omega ↔ Run.run q x y n := by
  constructor
  · rintro ⟨k,pc,R,B,nk,m,r,t,_⟩
    exact ⟨k,pc,R,B,nk,m,r,t⟩
  · rintro ⟨k,pc,R,B,nk,m,r,t⟩
    refine ⟨k,pc,R,B,nk,m,r,t,?_⟩
    intro i v
    have g := (t.2.2.2.2.1 i v).1
    have u := (pr.2.2.1.2 _ g).1
    exact ((t.1 i ((h.succ_iff ..).mpr (.inr v))).2 _ u).1

theorem computes_ok (w z o d x y l op reg yes no : Nat)
    (a : s w = M.omega) (b : s z = M.empty) (c : s o = M.one) (e : s d = M.two)
    (rx : real M (s x)) (ry : real M (s y)) :
    (computesF w z o d x y l op reg yes no).holds M.mem s ↔
    Oracle.tables M (s l) (s op) (s reg) (s yes) (s no) ∧
      ∀ n, nat M n → Run.run (Run.F.prog (M:=M) s l op reg yes no) (s x) (s y) n := by
  rw [computesF,both_ok,tables_ok h s _ _ _ _ _ _ a,all_ok]
  apply and_congr_right
  intro pr
  apply forall_congr'
  intro n
  rw [imp_ok,mem_ok]
  simp only [push,a]
  apply imp_congr_right
  intro nn
  have v := Run.F.all_ok' h (push n s) (w+1) (z+1) (o+1) (d+1) (x+1) (y+1) 0 (w+1)
    (l+1) (op+1) (reg+1) (yes+1) (no+1) a b c e rx ry nn pr
  simp only [push,a] at v
  exact v.trans (stopped_omega h (q:=Run.F.prog (M:=M) s l op reg yes no) pr _ _ n)

theorem tle_ok (w z o d x y : Nat)
    (a : s w = M.omega) (b : s z = M.empty) (c : s o = M.one) (e : s d = M.two)
    (rx : real M (s x)) (ry : real M (s y)) :
    (tleF w z o d x y).holds M.mem s ↔ tle M (s x) (s y) := by
  have r := fun l op reg yes no => computes_ok h (push no (push yes (push reg (push op (push l s)))))
    (w+5) (z+5) (o+5) (d+5) (x+5) (y+5) 4 3 2 1 0 a b c e rx ry
  simp only [tleF,some_ok,r,Oracle.tables,and_assoc,push]
  rfl

end Brief824.Degree.Lower
