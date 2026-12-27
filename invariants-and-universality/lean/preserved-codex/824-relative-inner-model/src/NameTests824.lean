import Recipes824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

namespace F
include h
theorem action_ok (v : Nat → M.obj) (w z p k x y t : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (actionF w z p k x y t).holds M.mem v ↔ action M (v p) (v k) (v x) (v y) (v t) := by
  let V := fun X c s => push s (push c (push X v))
  have l := fun X c s => level_ok h (V X c s) (w+3) (z+3) (p+3) (x+3) 2 u d
  have r := fun X c s => expr_ok h (V X c s) (w+3) 1 u
  have a := fun X c s => env_ok h (V X c s) (w+3) 2 0 u
  have b := fun X c s => defines_ok h (V X c s) (w+3) (z+3) (p+3) 2 1 0 (t+3) u d
  simp only [actionF,either_ok,both_ok,numeral_ok h _,ord_ok _ h,all_ok,equiv_ok,mem_ok,eq_ok,
    Rank.F.ordinal_ok _,some_ok,l,r,a,b,V,push,action]

theorem entry_ok (v : Nat → M.obj) (D n i t : Nat) :
    (entryF D n i t).holds M.mem v ↔ entry M (v D) (v n) (v i) (v t) := by
  simp only [entryF,some_ok,both_ok,node_ok h _,mem_ok,push,entry]
  exact ⟨fun ⟨_,e,v⟩ => e ▸ v,fun t => ⟨_,rfl,t⟩⟩

theorem rec_ok (v : Nat → M.obj) (w z p D n i t : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (recipeF w z p D n i t).holds M.mem v ↔ recipe M (v p) (v D) (v n) (v i) (v t) := by
  have a := fun k j b c x y =>
    action_ok h (push y (push x (push c (push b (push j (push k v))))))
      (w+6) (z+6) (p+6) 5 1 0 (t+6) u d
  simp only [recipeF,either_ok,both_ok,Rank.F.ordinal_ok _,pack_ok h _,some_ok,previousF,
    mem_ok,entry_ok h _,a,push,d,recipe,previous]

theorem records_ok (v : Nat → M.obj) (w z p D : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (recordsF w z p D).holds M.mem v ↔ records M (v p) (v D) := by
  have a := fun n i t => rec_ok h (push t (push i (push n v))) (w+3) (z+3) (p+3) (D+3) 2 1 0 u d
  simp only [recordsF,all_ok,imp_ok,entry_ok h _,both_ok,mem_ok,Rank.F.ordinal_ok _,a,push,u,records,nat]

theorem denotes_ok (v : Nat → M.obj) (w z p i t : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (denotesF w z p i t).holds M.mem v ↔ denotes M (v p) (v i) (v t) := by
  have a := fun D n => records_ok h (push n (push D v)) (w+2) (z+2) (p+2) 1 u d
  simp only [denotesF,some_ok,both_ok,a,entry_ok h _,push,denotes]

theorem named_ok (v : Nat → M.obj) (w z p t : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (namedF w z p t).holds M.mem v ↔ named M (v p) (v t) := by
  rw [namedF,some_ok]
  exact exists_congr fun x => denotes_ok h (push x v) (w+1) (z+1) (p+1) 0 (t+1) u d
end F
end Brief824.Relative
