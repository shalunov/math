module
public import CanonicalPacketCutExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.VariablePacketCut
open PacketCut
noncomputable section
variable {V : Type u} (A : ParentRelation V)

structure Rule where
  initial : V → Cardinal.{u}
  switch : V → Cardinal.{u} → Option Cardinal.{u}
  monotone : ∀ x b d, switch x b = some d → b ≤ d

structure Cell (V : Type u) where
  head : V
  scale : Cardinal.{u}

def below (x y : V) : Prop := A.rank x < A.rank y

theorem below_wf : WellFounded (below A) := (measure A.rank).wf

variable (F : Rule (V := V))

def step (x : V) (past : ∀ y, below A y x → Cell V) : Cell V :=
  if h : ∃ y, A.R y x then
    let y := h.choose
    let s := past y (A.raises h.choose_spec)
    (F.switch y s.scale).elim s (fun d => ⟨x,d⟩)
  else ⟨x,F.initial x⟩

def cell (x : V) : Cell V := (below_wf A).fix (step A F) x

theorem cell_eq (x : V) :
    cell A F x = step A F x (fun y _ => cell A F y) :=
  (below_wf A).fix_eq (step A F) x

theorem cell_root {x : V} (h : ¬∃ y, A.R y x) : cell A F x = ⟨x,F.initial x⟩ := by
  rw [cell_eq,step,dite_eq_right h]

theorem cell_child {x y : V} (h : A.R x y) :
    cell A F y = (F.switch x (cell A F x).scale).elim (cell A F x) (fun d => ⟨y,d⟩) := by
  rw [cell_eq A F y,step]
  have he : ∃ t, A.R t y := ⟨x,h⟩
  rw [dite_eq_left he,A.unique he.choose_spec h]

theorem cell_head_fixed (x : V) : cell A F (cell A F x).head = cell A F x := by
  induction x using (below_wf A).induction with
  | h x ih =>
    by_cases he : ∃ y, A.R y x
    · let y := he.choose
      have hy := he.choose_spec
      have hstep := cell_child A F hy
      cases hs : F.switch y (cell A F y).scale with
      | none =>
        rw [hs] at hstep
        change cell A F x = cell A F y at hstep
        rw [hstep]
        exact ih y (A.raises hy)
      | some d =>
        rw [hs] at hstep
        have hh : (cell A F x).head = x := congrArg Cell.head hstep
        rw [hh]
    · rw [cell_root A F he]
      exact cell_root A F he

def KeepAt (b : Cardinal.{u}) (x y : V) : Prop := A.R x y ∧ F.switch x b = none

theorem reaches_cell_head (x : V) :
    Relation.ReflTransGen (KeepAt A F (cell A F x).scale) (cell A F x).head x := by
  induction x using (below_wf A).induction with
  | h x ih =>
    by_cases he : ∃ y, A.R y x
    · let y := he.choose
      have hy := he.choose_spec
      have hstep := cell_child A F hy
      cases hs : F.switch y (cell A F y).scale with
      | none =>
        rw [hs] at hstep
        change cell A F x = cell A F y at hstep
        rw [hstep]
        exact (ih y (A.raises hy)).tail ⟨hy,hs⟩
      | some d =>
        rw [hs] at hstep
        have hh : (cell A F x).head = x := congrArg Cell.head hstep
        rw [hh]
    · have hh : (cell A F x).head = x := congrArg Cell.head (cell_root A F he)
      rw [hh]

theorem same_cell_along (z : V) {y : V}
    (h : Relation.ReflTransGen (KeepAt A F (cell A F z).scale) z y) :
    cell A F y = cell A F z := by
  induction h with
  | refl => rfl
  | @tail u v _ he ih =>
    rw [cell_child A F he.1,ih,he.2]
    rfl

theorem exact_cell_cone {r : V} (hHead : (cell A F r).head = r) (x : V) :
    cell A F x = cell A F r ↔ Relation.ReflTransGen (KeepAt A F (cell A F r).scale) r x := by
  constructor
  · intro h
    have hh := reaches_cell_head A F x
    rwa [h,hHead] at hh
  · exact same_cell_along A F r

theorem scale_monotone {x y : V} (h : A.R x y) :
    (cell A F x).scale ≤ (cell A F y).scale := by
  rw [cell_child A F h]
  cases hs : F.switch x (cell A F x).scale with
  | none => exact le_rfl
  | some d => exact F.monotone x (cell A F x).scale d hs

theorem new_cell_at_switch {x y : V} {d : Cardinal.{u}} (h : A.R x y)
    (he : F.switch x (cell A F x).scale = some d) :
    cell A F y = ⟨y,d⟩ := by rw [cell_child A F h,he]; rfl

theorem kept_rank {b : Cardinal.{u}} {x y : V}
    (h : Relation.ReflTransGen (KeepAt A F b) x y) : A.rank x ≤ A.rank y := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (A.raises he.1).le

theorem cut_relation_of_new_cell {x y : V} (h : A.R x y)
    (he : (cell A F y).head = y) :
    F.switch x (cell A F x).scale = some (cell A F y).scale := by
  cases hs : F.switch x (cell A F x).scale with
  | none =>
    have hh := cell_child A F h
    rw [hs] at hh
    change cell A F y = cell A F x at hh
    have hR := reaches_cell_head A F x
    have hh' : (cell A F x).head = y := (congrArg Cell.head hh).symm.trans he
    rw [hh'] at hR
    exact ((A.raises h).not_ge (kept_rank A F hR)).elim
  | some d =>
    have hh := new_cell_at_switch A F h hs
    rw [hh]

#print axioms exact_cell_cone
#print axioms scale_monotone
#print axioms cut_relation_of_new_cell
end
end IU.Root.BlockIncidence.VariablePacketCut
