import IU1643Transport
import IUFragment

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL IUActualGroundForcing.Membership
variable {D : Book} {M : Set V} {G : Set P}

def trT : Term → T
  | .var i => .v i
  | .pair a b => opair (trT a) (trT b)

def trF : Formula → F
  | .mem a b => .mem (trT a) (trT b)
  | .eq a b => .eq (trT a) (trT b)
  | .conj a b => both (trF a) (trF b)
  | .disj a b => either (trF a) (trF b)
  | .imp a b => .imp (trF a) (trF b)
  | .iff a b => iffF (trF a) (trF b)
  | .neg a => neg (trF a)
  | .all a => .all (trF a)
  | .ex a => ex (trF a)
  | .ball t a => .all (.imp (.mem (.v 0) ((trT t).sub skip)) (trF a))
  | .bex t a => ex (both (.mem (.v 0) ((trT t).sub skip)) (trF a))

theorem term_val (l : List V) (t : Term) : ev (envOf l) (trT t) = t.eval l := by
  induction t with
  | var n =>
    induction l generalizing n with
    | nil => cases n <;> rfl
    | cons x l ih =>
      cases n with
      | zero => rfl
      | succ n => exact ih n
  | pair a b u v =>
    change ZFSet.pair (ev (envOf l) (trT a)) (ev (envOf l) (trT b)) = _
    rw [u,v]; rfl

def ambient (l : List V) : Formula → Prop
  | .mem a b => a.eval l ∈ b.eval l
  | .eq a b => a.eval l = b.eval l
  | .conj a b => ambient l a ∧ ambient l b
  | .disj a b => ambient l a ∨ ambient l b
  | .imp a b => ambient l a → ambient l b
  | .iff a b => ambient l a ↔ ambient l b
  | .neg a => ¬ ambient l a
  | .all a => ∀ x, ambient (x::l) a
  | .ex a => ∃ x, ambient (x::l) a
  | .ball t a => ∀ x ∈ t.eval l, ambient (x::l) a
  | .bex t a => ∃ x ∈ t.eval l, ambient (x::l) a

theorem weaken (x : V) (l : List V) (t : Term) :
    ev (push x (envOf l)) ((trT t).sub skip) = t.eval l :=
  (ev_sub _ _ _).trans (term_val l t)

theorem ambient_iff (l : List V) (p : Formula) : sat (envOf l) (trF p) ↔ ambient l p := by
  induction p generalizing l <;>
    simp only [trF,sat_both,sat_either,sat_iff,sat_neg,sat_ex,sat,term_val,weaken,ev,push,
      ambient, *] <;>
      simp only [show ∀ (x : V) (l : List V), push x (envOf l) = envOf (x::l) from fun _ _ => rfl, *]

variable (g : Ground D M G)
include g

theorem term_closed (t : Term) {l : List V} (hl : elem M l) : t.eval l ∈ M :=
  (term_val l t) ▸ g.elementary.terms l hl (trT t)

theorem term_image (t : Term) {l : List V} (hl : elem M l) :
    t.eval (l.map (πM M)) = πM M (t.eval l) := by
  induction t with
  | var n =>
    induction l generalizing n with
    | nil => exact (π_empty M).symm
    | cons x l ih =>
      cases n with
      | zero => rfl
      | succ n => exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) n
  | pair a b u v =>
    rw [Term.eval,Term.eval,u,v,π_pair g (term_closed g a hl) (term_closed g b hl)]

theorem truth_image (p : Formula) {l : List V} (hl : elem M l) :
    p.eval (world g) (l.map (πM M)) ↔ inside M l (trF p) := by
  have sub {x : V} {l : List V} (hx : x ∈ M) (h : elem M l) : elem M (x::l) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact h _ hy
  induction p generalizing l with
  | eq a b =>
    rw [Formula.eval,term_image g _ hl,term_image g _ hl,trF,inside,term_val,term_val]
    exact ⟨π_inj g (term_closed g a hl) (term_closed g b hl),congrArg _⟩
  | mem a b =>
    rw [Formula.eval,term_image g _ hl,term_image g _ hl,trF,inside,term_val,term_val]
    exact π_mem g (term_closed g a hl) _
  | neg a ia => exact not_congr (ia hl)
  | imp a b ia ib => exact imp_congr (ia hl) (ib hl)
  | conj a b ia ib =>
    apply Iff.trans (and_congr (ia hl) (ib hl))
    simp [trF,FOL.both,neg,inside]
  | disj a b ia ib =>
    apply Iff.trans (or_congr (ia hl) (ib hl))
    simp [trF,FOL.either,neg,inside,imp_iff_or_not,or_comm]
  | iff a b ia ib =>
    apply Iff.trans (iff_congr (ia hl) (ib hl))
    simp [trF,iffF,FOL.both,neg,inside,iff_iff_implies_and_implies]
  | all a ia =>
    constructor
    · exact fun h x hx => (ia (sub hx hl)).mp (h _ (π_world g hx))
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := (mem_world g _).mp hy
      exact (ia (sub hx hl)).mpr (h x hx)
  | ex a ia =>
    constructor
    · rintro ⟨y,hy,h⟩ no
      obtain ⟨x,hx,rfl⟩ := (mem_world g _).mp hy
      exact no x hx ((ia (sub hx hl)).mp h)
    · intro h
      by_contra no
      exact h fun x hx e => no ⟨_,π_world g hx,(ia (sub hx hl)).mpr e⟩
  | ball t a ia =>
    rw [Formula.eval,term_image g _ hl]
    constructor
    · intro h x hx z
      have w : x ∈ t.eval l := weaken x l t ▸ (show x ∈ ev (push x (envOf l))
        ((trT t).sub skip) from z)
      exact (ia (sub hx hl)).mp (h _ ((π_mem g hx _).mpr w))
    · intro h y hy
      obtain ⟨x,hx,e,rfl⟩ := (mem_π M _ _).mp hy
      exact (ia (sub hx hl)).mpr (h x hx (show x ∈ ev (push x (envOf l))
        ((trT t).sub skip) by rwa [weaken]))
  | bex t a ia =>
    rw [Formula.eval,term_image g _ hl]
    constructor
    · rintro ⟨y,hy,b⟩ no
      obtain ⟨x,hx,e,rfl⟩ := (mem_π M _ _).mp hy
      exact no x hx fun f => f (show x ∈ ev (push x (envOf l))
        ((trT t).sub skip) by rwa [weaken]) ((ia (sub hx hl)).mp b)
    · intro h
      by_contra no
      apply h
      intro x hx z
      apply z
      intro w b
      have e : x ∈ t.eval l := weaken x l t ▸ (show x ∈ ev (push x (envOf l))
        ((trT t).sub skip) from w)
      exact no ⟨_,(π_mem g hx _).mpr e,(ia (sub hx hl)).mpr b⟩

theorem transfer (p : Formula) {l : List V} (hl : elem M l) :
    p.eval (world g) (l.map (πM M)) ↔ ambient l p :=
  (truth_image g p hl).trans ((g.elementary.truth l hl _).trans (ambient_iff l _))

end
end InvariantsUniversality.FixedMoving.Iteration
