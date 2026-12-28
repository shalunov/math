import IU1077SignedArm
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

open Cancellation
variable (P : Parameters)

def PureOne (i : P.Label) := P.rank i = 1 ∧ i.val.2 = none

theorem pure_one_eq {i : P.Label} (h : P.PureOne i)
    {j : Fin 2} {b : Bool} (a : i.val.1 = [(j,b)]) :
    P.relator i = spell (replicate P.p.val (j,b)) := by
  have e : i.val = ([(j,b)],none) := Prod.ext a h.2
  rw [relator,e,first_word,spell_power]

theorem pure_one_arm {c : Cell P.Label} (h : P.PureOne c.idx) :
    ∃ (j : Fin 2) (b : Bool) (u : Word), c.idx.val.1 = [(j,b)] ∧
      (spell u)⁻¹*c.path ∈ Subgroup.zpowers (of j : F₂) ∧
      Arm P.p.val (c.word P.relator) u (j,if c.pos then b else !b) := by
  obtain ⟨⟨j,b⟩,e⟩ := length_eq_one_iff.mp (show c.idx.val.1.length = 1 from h.1)
  obtain ⟨u,hu,t⟩ := conjugate_arm P.p.val P.p.property.pos c.path
    (j,if c.pos then b else !b)
  refine ⟨j,b,u,e,hu,?_⟩
  rw [Cell.word,P.pure_one_eq h e]
  cases he : c.pos
  · rw [he] at t
    simp only [Bool.false_eq_true,ite_false,block_reverse] at t ⊢
    exact t
  rw [he] at t
  exact t

theorem letter_twins (j : Fin 2) (b c : Bool) :
    Twins (value (P.q 0) [(j,b)]) (value (P.q 0) [(j,c)]) := by
  by_cases e : c = b
  · subst c; exact .inl (.refl _)
  have f : spell [(j,b)] = (spell [(j,c)])⁻¹ := by
    cases b <;> cases c <;> first | contradiction | rfl
  right
  rw [value,value,f,_root_.map_inv]

theorem one_unique {i l : P.Label} (hi : P.PureOne i) (hl : P.PureOne l)
    {j : Fin 2} {b c : Bool} (u : i.val.1 = [(j,b)]) (v : l.val.1 = [(j,c)]) :
    i = l ∧ b = c := by
  have e := period_unique (P.q 0) (P.new_key (k := 0) hi.1).1 (P.new_key (k := 0) hl.1).1
    (by rw [u,v]; exact P.letter_twins ..)
  refine ⟨Subtype.ext (Prod.ext e (hi.2.trans hl.2.symm)),?_⟩
  rw [u,v] at e
  simpa only [List.cons.injEq,Prod.mk.injEq,true_and,and_true] using e

end
end IU1077.Graded.Parameters
