import RelativeTests824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

namespace F
def extendF (w z s x t : Nat) := someQ (consF (w+1) (z+1) 0 (s+1) (x+1) (t+1))
def look (s i x : Nat) := someQ (both (numeral i 0) (cell (s+1) 0 (x+1)))

def instanceF : Formula → Nat → Nat → Nat → Nat → Formula
  | .eq i j, _,_,_,s => someQ (both (look (s+1) i 0) (look (s+1) j 0))
  | .mem i j, _,_,_,s => someQ (someQ (both (look (s+2) i 1)
      (both (look (s+2) j 0) (.mem 1 0))))
  | .bot, _,_,_,_ => .bot
  | .imp f g, w,z,p,s => .imp (instanceF f w z p s) (instanceF g w z p s)
  | .all f, w,z,p,s => .all (.imp (insideF (w+1) (z+1) (p+1) 0) (.all
      (.imp (extendF (w+2) (z+2) (s+2) 1 0) (instanceF f (w+2) (z+2) (p+2) 0))))

def enoughF : Formula → Nat → Nat → Nat → Nat → Nat → Formula
  | .imp f g,w,z,p,Y,s => both (enoughF f w z p Y s) (enoughF g w z p Y s)
  | .all f,w,z,p,Y,s => both (enoughF f w z p Y s) (.imp (neg (instanceF (.all f) w z p s))
    (someQ (someQ (both (.mem 1 (Y+2)) (both (extendF (w+2) (z+2) (s+2) 1 0)
      (neg (instanceF f (w+2) (z+2) (p+2) 0)))))))
  | _,_,_,_,_,_ => .eq 0 0

include h
theorem extend_ok (v : Nat → M.obj) (w z s x t : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (extendF w z s x t).holds M.mem v ↔ extend M (v s) (v x) (v t) := by
  rw [extendF,some_ok]
  exact exists_congr fun Y => cons_ok h (push Y v) (w+1) (z+1) 0 (s+1) (x+1) (t+1) u d

theorem look_ok (v : Nat → M.obj) (s i x : Nat) :
    (look s i x).holds M.mem v ↔ M.atPair (v s) (number M i) (v x) := by
  simp only [look,some_ok,both_ok,numeral_ok h _,cell_ok _ h,push]
  exact ⟨fun ⟨_,e,m⟩ => e ▸ m,fun m => ⟨_,rfl,m⟩⟩

theorem instance_ok (f : Formula) (v : Nat → M.obj) (w z p s : Nat)
    (u : v w = M.omega) (d : v z = M.empty) :
    (instanceF f w z p s).holds M.mem v ↔ instanceAt M (v p) (v s) f := by
  induction f generalizing v w z p s with
  | eq | mem =>
    simp only [instanceF,some_ok,both_ok,look_ok h _,mem_ok,push,instanceAt]
  | bot => exact Iff.rfl
  | imp f g ih jh => exact imp_congr (ih _ _ _ _ _ u d) (jh _ _ _ _ _ u d)
  | all f ih =>
    rw [instanceF,all_ok,instanceAt]
    refine forall_congr' fun x => imp_congr (inside_ok h (push x v) (w+1) (z+1) (p+1) 0 u d) ?_
    rw [all_ok]
    exact forall_congr' fun t => imp_congr
      (extend_ok h (push t (push x v)) (w+2) (z+2) (s+2) 1 0 u d)
      (ih (push t (push x v)) (w+2) (z+2) (p+2) 0 u d)

theorem enough_ok (f : Formula) (v : Nat → M.obj) (w z p Y s : Nat)
    (u : v w = M.omega) (d : v z = M.empty) :
    (enoughF f w z p Y s).holds M.mem v ↔ enough M (v p) (v Y) (v s) f := by
  induction f with
  | imp f g ih jh => exact (both_ok ..).trans (and_congr ih jh)
  | all f ih =>
    rw [enoughF,both_ok,ih,enough]
    refine and_congr Iff.rfl (imp_congr (not_congr (instance_ok h _ v w z p s u d)) ?_)
    have a := fun x t => extend_ok h (push t (push x v)) (w+2) (z+2) (s+2) 1 0 u d
    have b := fun x t => instance_ok h f (push t (push x v)) (w+2) (z+2) (p+2) 0 u d
    simp only [some_ok,both_ok,mem_ok,a,neg_ok,b,push]
  | _ => exact iff_of_true rfl trivial
end F
end Brief824.Relative
