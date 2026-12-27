import DefP824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- Each entry is the union of Def_p of all strictly earlier entries.
This form handles zero, successors and limits with a single recursion. -/
def accum (M : Sets.{u}) (p G a x : M.obj) :=
  ∃ i Y, M.mem i a ∧ M.atPair G i Y ∧ produced M p Y x
def closed (M : Sets.{u}) (p G : M.obj) :=
  ∀ a X, M.atPair G a X →
    (∀ i, M.mem i a → ∃ Y, M.atPair G i Y) ∧ (∀ x, M.mem x X ↔ accum M p G a x)
def level (M : Sets.{u}) (p a X : M.obj) :=
  ∃ G, closed M p G ∧ M.atPair G a X
def single (M : Sets.{u}) (p a : M.obj) :=
  ∀ X Y, level M p a X → level M p a Y → X = Y
def graph (M : Sets.{u}) (p a G : M.obj) :=
  ∀ t, M.mem t G ↔ ∃ i Y, M.mem i a ∧ level M p i Y ∧ t = M.ordered i Y
def realized (M : Sets.{u}) (p a : M.obj) := ∃ X, level M p a X
def inside (M : Sets.{u}) (p x : M.obj) :=
  ∃ a X, M.Ordinal a ∧ level M p a X ∧ M.mem x X

namespace F
def accumF (w z p G a x : Nat) := someQ (someQ (both (.mem 1 (a+2))
  (both (cell (G+2) 1 0) (producedF (w+2) (z+2) (p+2) 0 (x+2)))))
def closedF (w z p G : Nat) := Formula.all (.all (.imp (cell (G+2) 1 0)
  (both (.all (.imp (.mem 0 2) (someQ (cell (G+4) 1 0))))
    (.all (equiv (.mem 0 1) (accumF (w+3) (z+3) (p+3) (G+3) 2 0))))))
def levelF (w z p a X : Nat) := someQ (both (closedF (w+1) (z+1) (p+1) 0)
  (cell 0 (a+1) (X+1)))
def insideF (w z p x : Nat) := someQ (someQ (both (Rank.F.ordinal 1)
  (both (levelF (w+2) (z+2) (p+2) 1 0) (.mem (x+2) 0))))

include h
theorem accum_ok (v : Nat → M.obj) (w z p G a x : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (accumF w z p G a x).holds M.mem v ↔ accum M (v p) (v G) (v a) (v x) := by
  have e := fun i Y => produced_ok h (push Y (push i v)) (w+2) (z+2) (p+2) 0 (x+2) u d
  simp only [accumF,some_ok,both_ok,mem_ok,cell_ok _ h,e,push,accum]

theorem closed_ok (v : Nat → M.obj) (w z p G : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (closedF w z p G).holds M.mem v ↔ closed M (v p) (v G) := by
  have e := fun a X x => accum_ok h (push x (push X (push a v))) (w+3) (z+3) (p+3) (G+3) 2 0 u d
  simp only [closedF,all_ok,imp_ok,cell_ok _ h,both_ok,mem_ok,some_ok,equiv_ok,e,push,closed]

theorem level_ok (v : Nat → M.obj) (w z p a X : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (levelF w z p a X).holds M.mem v ↔ level M (v p) (v a) (v X) := by
  have e := fun G => closed_ok h (push G v) (w+1) (z+1) (p+1) 0 u d
  simp only [levelF,some_ok,both_ok,cell_ok _ h,e,push,level]

theorem inside_ok (v : Nat → M.obj) (w z p x : Nat) (u : v w = M.omega) (d : v z = M.empty) :
    (insideF w z p x).holds M.mem v ↔ inside M (v p) (v x) := by
  have e := fun a X => level_ok h (push X (push a v)) (w+2) (z+2) (p+2) 1 0 u d
  simp only [insideF,some_ok,both_ok,Rank.F.ordinal_ok _,e,mem_ok,push,inside]
end F

include h
theorem ordinal_induction (P : M.obj → Prop) (q : Formula) (s : Nat → M.obj)
    (definable : ∀ x, q.holds M.mem (push x s) ↔ P x)
    (step : ∀ a, M.Ordinal a → (∀ i, M.mem i a → P i) → P a) :
    ∀ a, M.Ordinal a → P a := by
  intro a oa
  obtain ⟨S,t⟩ := h.separation (neg q) s (M.succ a)
  have e : ∀ i, M.mem i S ↔ M.mem i (M.succ a) ∧ ¬ P i := by
    intro i
    rw [t,neg_ok,definable]
  apply Classical.byContradiction
  intro v
  obtain ⟨i,m,b⟩ := h.foundation S (h.ne_empty ((e _).mpr ⟨(h.succ_iff ..).mpr (.inl rfl),v⟩))
  obtain ⟨u,d⟩ := (e _).mp m
  have o := h.succ_ord oa
  exact d (step i (ZF.downward o u) fun j w =>
    Classical.byContradiction fun z => b j w ((e _).mpr ⟨o.1 _ u _ w,z⟩))

theorem level_unique (p : M.obj) : ∀ a, M.Ordinal a → single M p a := by
  let v := push M.omega (push M.empty fun _ => p)
  let q := Formula.all (.all (.imp (F.levelF 3 4 5 2 1) (.imp (F.levelF 3 4 5 2 0) (.eq 1 0))))
  refine ordinal_induction h (single M p) q v ?_ ?_
  · intro x
    have e := fun a b => F.level_ok h (push b (push a (push x v))) 3 4 5 2 1 rfl rfl
    have f := fun a b => F.level_ok h (push b (push a (push x v))) 3 4 5 2 0 rfl rfl
    simp only [q,all_ok,imp_ok,e,f,eq_ok,push,v,single]
  rintro a _ ih X Y ⟨G,g,b⟩ ⟨H,k,t⟩
  apply h.ext
  intro x
  rw [(g a X b).2,(k a Y t).2]
  constructor
  · rintro ⟨i,Z,m,u,z⟩
    obtain ⟨W,w⟩ := (k a Y t).1 i m
    obtain rfl := ih _ m Z W ⟨_,g,u⟩ ⟨_,k,w⟩
    exact ⟨_,_,m,w,z⟩
  · rintro ⟨i,Z,m,u,z⟩
    obtain ⟨W,w⟩ := (g a X b).1 i m
    obtain rfl := ih _ m Z W ⟨_,k,u⟩ ⟨_,g,w⟩
    exact ⟨_,_,m,w,z⟩
end Brief824.Relative
