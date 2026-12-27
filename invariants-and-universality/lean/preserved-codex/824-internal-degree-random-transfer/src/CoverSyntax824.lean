import CoinSyntax824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

def startsF (w d x s l : Nat) :=
  both (.mem l w) (both (mapGraph s l d) (.all (.imp (.mem 0 (s+1)) (.mem 0 (x+1)))))
def coversF (w d U x : Nat) :=
  someQ (someQ (both (.mem 1 (U+2)) (startsF (w+2) (d+2) (x+2) 1 0)))
def atLevelF (w d U n t : Nat) :=
  both (mapGraph t n d) (someQ (someQ (both (.mem 1 (U+2))
    (both (either (.eq 0 (n+2)) (.mem 0 (n+2))) (startsF (w+2) (d+2) (t+2) 1 0)))))
def openF (w d U k : Nat) : Formula :=
  .all (.imp (.mem 0 (w+1)) (someQ (both
    (.all (.imp (atLevelF (w+3) (d+3) (U+3) 2 0) (.mem 0 1)))
    (someQ (packsF (k+3) 2 1 0 (d+3))))))
variable (v : Nat → M.obj)
include h

theorem starts_ok (w d x s l : Nat) (a : v w = M.omega) (b : v d = M.two)
    {D : M.obj} (mx : M.Map (v x) D M.two) (sub : nat M (v l) → M.sub (v l) D) :
    (startsF w d x s l).holds M.mem v ↔ cylinder M (v x) (v s) (v l) := by
  simp only [startsF,cylinder,both_ok,mem_ok,mapGraph_ok h,all_ok,imp_ok,push,a,b]
  refine and_congr_right fun nl => and_congr_right fun ms => ?_
  constructor
  · intro z i u
    exact (h.fmap mx (z _ (ms.2 _ u).2)).2
  · intro t y m
    obtain ⟨i,u,rfl⟩ := ms.1 y m
    rw [← t i u]
    exact (mx.2 _ (sub nl _ u)).2

theorem covers_ok (w d U x : Nat) (a : v w = M.omega) (b : v d = M.two)
    (rx : real M (v x)) :
    (coversF w d U x).holds M.mem v ↔ openCover M (v U) (v x) := by
  have e := fun s l => starts_ok h (push l (push s v)) (w+2) (d+2) (x+2) 1 0 a b rx
    (fun nl _ t => h.lt_nat nl t)
  simp only [coversF,some_ok,both_ok,mem_ok,e,push,openCover]

theorem level_ok (w d U n t : Nat) (a : v w = M.omega) (b : v d = M.two) (nn : nat M (v n)) :
    (atLevelF w d U n t).holds M.mem v ↔ covered M (v U) (v n) (v t) := by
  rw [atLevelF,both_ok,mapGraph_ok h,b,covered]
  refine and_congr_right fun r => ?_
  simp only [some_ok,both_ok,mem_ok,either_ok,eq_ok,push,h.succ_iff]
  refine exists_congr fun s => exists_congr fun l => and_congr_right fun _ => and_congr_right fun p => ?_
  apply starts_ok h (push l (push s v)) (w+2) (d+2) (t+2) 1 0 a b r
  intro _
  rcases p with e|e
  · exact e.symm ▸ (show M.sub (v n) (v n) from fun _ => id)
  · exact (ZF.downward h.omega_ord nn).1 l e

theorem open_ok (w d U k : Nat) (a : v w = M.omega) (b : v d = M.two) :
    (openF w d U k).holds M.mem v ↔ smallOpen M (v U) (v k) := by
  rw [openF,all_ok]
  apply forall_congr'
  intro n
  rw [imp_ok,mem_ok]
  change (M.mem n (v w) → _) ↔ _
  rw [a]
  refine imp_congr_right fun nn => ?_
  have l := fun D t => level_ok h (push t (push D (push n v))) (w+3) (d+3) (U+3) 2 0 a b nn
  have f := fun D J => packs_ok h (push J (push D (push n v))) (k+3) 2 1 0 (d+3) b
  simp only [some_ok,both_ok,imp_ok,all_ok,l,f,push,mem_ok]
end Brief824.Degree
