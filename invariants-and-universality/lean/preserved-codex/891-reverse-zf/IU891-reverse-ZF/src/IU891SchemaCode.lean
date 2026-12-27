import IU891MembershipSyntax

/-! Parameter support and the two actual schema assignments. -/
set_option autoImplicit false
noncomputable section
open FirstOrder FirstOrder.Language
open InvariantsUniversality.Internal884
open IU823FO
open IU16410 (push)
open scoped Classical

namespace IU891.ReverseZF

universe u
attribute [local instance] structureOf
variable {X : Type u} {ι : Type} {M : Model.{u}}

/-- Keep the first occurrence of each parameter in syntax order.
    Distinguished variables never enter the parameter table. -/
def params (p : lang.Formula (X ⊕ ι)) : List X :=
  ((occurrences p).filterMap Sum.getLeft?).eraseDups

theorem mem_params (p : lang.Formula (X ⊕ ι)) (a : X) :
    a ∈ params p ↔ Sum.inl a ∈ occurrences p := by
  rw [params, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, he⟩
    cases b with
    | inl b => obtain rfl : b = a := Option.some.inj he; exact hb
    | inr _ => contradiction
  · exact fun h => ⟨.inl a, h, rfl⟩

def table (M : Model.{u}) (p : lang.Formula (M.obj ⊕ ι)) (i : ℕ) : M.obj :=
  (params p)[i]?.getD M.empty

theorem table_read (p : lang.Formula (M.obj ⊕ ι)) (a : M.obj)
    (h : Sum.inl a ∈ occurrences p) : table M p ((params p).idxOf a) = a := by
  rw [table, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ((mem_params p a).2 h)),
      List.getElem_idxOf]
  rfl

theorem table_default (p : lang.Formula (M.obj ⊕ ι)) (i : ℕ)
    (h : (params p).length ≤ i) : table M p i = M.empty := by
  rw [table, List.getElem?_eq_none h]
  rfl

/-- Addresses below d are reserved for the schema. -/
def code (p : lang.Formula (X ⊕ ι)) (d : ℕ) (slot : ι → Fin d) : IU16410.Formula :=
  compile p (Sum.elim
    (Sum.elim (fun a => (params p).idxOf a + d) (fun i => (slot i).val)) Fin.elim0)

theorem code_iff (p : lang.Formula (M.obj ⊕ ι)) (d : ℕ) (slot : ι → Fin d)
    (e : ι → M.obj) (s : ℕ → M.obj) (hs : ∀ i, s (slot i).val = e i)
    (ht : ∀ j, s (j + d) = table M p j) :
    (code p d slot).holds M.mem s ↔ p.Realize (Sum.elim id e) := by
  unfold code Formula.Realize
  refine compile_iff p _ _ _ _ ?_ (fun i => Fin.elim0 i)
  rintro (a|i) h
  · exact (ht _).trans (table_read p a h)
  · exact hs i

theorem unit_iff (p : lang.Formula (M.obj ⊕ Unit)) (x : M.obj) :
    (code p 1 (fun _ => 0)).holds M.mem (push x (table M p)) ↔
      p.Realize (Sum.elim id (fun _ => x)) :=
  code_iff p 1 (fun _ => 0) (fun _ => x) _ (fun _ => rfl) (fun _ => rfl)

/-- Replacement pushes the output after the input. -/
def boolSlot : Bool → Fin 2
  | false => 1
  | true => 0

theorem bool_iff (p : lang.Formula (M.obj ⊕ Bool)) (x y : M.obj) :
    (code p 2 boolSlot).holds M.mem (push y (push x (table M p))) ↔
      p.Realize (Sum.elim id (fun i => if i then y else x)) :=
  code_iff p 2 boolSlot (fun i => if i then y else x) _ (by intro i; cases i <;> rfl)
    (fun _ => rfl)

end IU891.ReverseZF
