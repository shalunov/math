import BoundedSem824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- The p-relative definability operator on a bounded set structure.
The stack s holds all parameters, and the argument is pushed in front. -/
def defines (M : Sets.{u}) (p X c s y : M.obj) :=
  ∀ u, M.mem u y ↔ M.mem u X ∧ ∀ t, cons M X s u t → trueAt M X p c t

def produced (M : Sets.{u}) (p X y : M.obj) :=
  ∃ c s, expression M c ∧ env M X s ∧ defines M p X c s y
def defP (M : Sets.{u}) (p X Y : M.obj) :=
  ∀ y, M.mem y Y ↔ produced M p X y

namespace F
def exprF (w c : Nat) := someQ (both (treeF (w+1) 0) (belowF 0 (w+1) (c+1)))
def truthF (w z X p c s : Nat) := someQ (someQ (both (treeF (w+2) 1)
  (both (belowF 1 (w+2) (c+2))
   (both (tableF (w+2) (z+2) (X+2) (p+2) 1 (w+2) 0) (cell 0 (c+2) (s+2))))))

def definesF (w z p X c s y : Nat) := Formula.all (equiv (.mem 0 (y+1))
  (both (.mem 0 (X+1)) (.all (.imp (consF (w+2) (z+2) (X+2) (s+2) 1 0)
    (truthF (w+2) (z+2) (X+2) (p+2) (c+2) 0)))))
def producedF (w z p X y : Nat) := someQ (someQ (both (exprF (w+2) 1)
  (both (envF (w+2) (X+2) 0) (definesF (w+2) (z+2) (p+2) (X+2) 1 0 (y+2)))))

include h
theorem expr_ok (v : Nat → M.obj) (w c : Nat) (u : v w = M.omega) :
    (exprF w c).holds M.mem v ↔ expression M (v c) := by
  have e := fun C => tree_ok h (push C v) (w+1) 0 u
  simp only [exprF,some_ok,both_ok,e,below_ok h _,push,u,expression]

theorem truth_ok (v : Nat → M.obj) (w z X p c s : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (truthF w z X p c s).holds M.mem v ↔ trueAt M (v X) (v p) (v c) (v s) := by
  have e := fun C T => tree_ok h (push T (push C v)) (w+2) 1 u
  have t := fun C T => table_ok h (push T (push C v)) (w+2) (z+2) (X+2) (p+2) 1 (w+2) 0 u d
  simp only [truthF,some_ok,both_ok,e,below_ok h _,t,cell_ok _ h,push,u,trueAt]

theorem defines_ok (v : Nat → M.obj) (w z p X c s y : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (definesF w z p X c s y).holds M.mem v ↔ defines M (v p) (v X) (v c) (v s) (v y) := by
  have e := fun x t => cons_ok h (push t (push x v)) (w+2) (z+2) (X+2) (s+2) 1 0 u d
  have r := fun x t => truth_ok h (push t (push x v)) (w+2) (z+2) (X+2) (p+2) (c+2) 0 u d
  simp only [definesF,all_ok,equiv_ok,mem_ok,both_ok,imp_ok,e,r,push,defines]

theorem produced_ok (v : Nat → M.obj) (w z p X y : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (producedF w z p X y).holds M.mem v ↔ produced M (v p) (v X) (v y) := by
  have e := fun c s => expr_ok h (push s (push c v)) (w+2) 1 u
  have r := fun c s => env_ok h (push s (push c v)) (w+2) (X+2) 0 u
  have a := fun c s => defines_ok h (push s (push c v)) (w+2) (z+2) (p+2) (X+2) 1 0 (y+2) u d
  simp only [producedF,some_ok,both_ok,e,r,a,push,produced]
end F

include h
theorem extension (p X c s : M.obj) : ∃ y, defines M p X c s y := by
  let q := Formula.all (.imp (F.consF 2 3 4 5 1 0) (F.truthF 2 3 4 6 7 0))
  let v := push M.omega (push M.empty (push X (push s (push p fun _ => c))))
  obtain ⟨y,b⟩ := h.separation q v X
  refine ⟨y,?_⟩
  intro u
  rw [b]
  refine and_congr Iff.rfl (forall_congr' ?_)
  intro t
  exact imp_congr (F.cons_ok h (push t (push u v)) 2 3 4 5 1 0 rfl rfl)
    (F.truth_ok h (push t (push u v)) 2 3 4 6 7 0 rfl rfl)

theorem successor (p X : M.obj) : ∃ Y, defP M p X Y ∧ ∀ Z, defP M p X Z → Z = Y := by
  obtain ⟨Y,j⟩ := h.separation (F.producedF 1 2 3 4 0)
    (push M.omega (push M.empty (push p fun _ => X))) (M.power X)
  have e : defP M p X Y := by
    intro y
    rw [j,F.produced_ok h _ _ _ _ _ _ rfl rfl]
    refine ⟨And.right,fun b => ⟨(h.power_spec ..).mpr ?_,b⟩⟩
    obtain ⟨_,_,_,_,f⟩ := b
    exact fun x m => ((f x).mp m).1
  exact ⟨Y,e,fun Z z => h.ext _ _ fun x => (z x).trans (e x).symm⟩
end Brief824.Relative
