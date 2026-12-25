import Framework
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Encoding

/-! The original hypotheses in an ordinary first-order language.
A point r i is a representative of the specified imaginary type. -/

namespace IU.Ch5

open FirstOrder

variable {M I : Type} (L : Language.{0,0}) [L.Structure M]

def Form (α : Type) : Set ((α → M) → Prop) :=
  {p | (∅ : Set M).Definable L p}

def Same (E : M → M → Prop) (a b : M) :=
  ∀ Q ∈ Form L Unit, (∀ x y : M, E x y → (Q (fun _ => x) ↔ Q (fun _ => y))) →
    (Q (fun _ => a) ↔ Q (fun _ => b))

/-- Separation in its equivalent finite-rectangles form, for nonempty local tuples. -/
def Separated (E : M → M → Prop) (a : M) :=
  ∀ {α : Type} [Finite α] {P : (α → M) → Prop}, P ∈ Form L α →
    ∀ (s : Set α), s.Nonempty →
    ∃ (n : ℕ) (F : Fin n → (s → M) → Prop) (G : Fin n → (↥(sᶜ) → M) → Prop),
    (∀ k, F k ∈ Form L s) ∧ (∀ k, G k ∈ Form L ↥(sᶜ)) ∧
    ∀ x : α → M, ∀ c : M, Same L E c a → (∀ t, E (x t) c ↔ t ∈ s) →
    (P x ↔ ∃ k, F k (fun t => x t.val) ∧ G k (fun t => x t.val))

structure Chosen (E : M → M → Prop) (r : I → M) : Prop where
  equiv : Equivalence E
  defined : (fun x : Bool → M => E (x false) (x true)) ∈ Form L Bool
  distinct : ∀ {i j}, Same L E (r i) (r j) → i = j
  separated : ∀ i, Separated L E (r i)
  infinite : ∀ i, {x | E x (r i)}.Infinite

variable {L} {E : M → M → Prop} {r : I → M}

theorem Same.symm {a b : M} (h : Same L E a b) : Same L E b a :=
  fun _ hQ inv => (h _ hQ inv).symm

theorem Same.trans {a b c : M} (h : Same L E a b) (k : Same L E b c) : Same L E a c :=
  fun _ hQ inv => (h _ hQ inv).trans (k _ hQ inv)

namespace Chosen
variable (C : Chosen L E r)

noncomputable def mark (_ : Chosen L E r) (a : M) : Option I := by
  classical
  exact if h : ∃ i, Same L E a (r i) then some h.choose else none

theorem mark_iff {a : M} {i : I} : C.mark a = some i ↔ Same L E a (r i) := by
  classical
  unfold mark
  split
  next h =>
    constructor
    · intro hi
      rw [← Option.some.inj hi]
      exact h.choose_spec
    · intro k
      exact congrArg some (C.distinct (h.choose_spec.symm.trans k))
  next h => exact iff_of_false (fun e => nomatch e) (fun k => h ⟨i,k⟩)

theorem mark_congr {a b : M} (h : Same L E a b) : C.mark a = C.mark b := by
  cases ha : C.mark a with
  | some i => exact ((C.mark_iff).mpr (h.symm.trans (C.mark_iff.mp ha))).symm
  | none =>
    cases hb : C.mark b with
    | none => rfl
    | some i => exact ha.symm.trans (C.mark_iff.mpr (h.trans (C.mark_iff.mp hb)))

variable [Countable L.Symbols]

noncomputable def theory : Theory M I where
  D := Form L
  count α _ := by
    refine (Set.countable_range (fun φ : L.Formula α =>
      (fun x : α → M => φ.Realize x))).mono ?_
    intro p hp
    obtain ⟨φ,hφ⟩ := Set.empty_definable_iff.mp (show (∅ : Set M).Definable L p from hp)
    exact ⟨φ, hφ.symm⟩
  pull := fun {_ _} _ _ {_} hp f => Set.Definable.preimage_comp f hp
  conj := fun {_} _ {_ _} hp hq => Set.Definable.inter hp hq
  neg := fun {_} _ {_} hp => Set.Definable.compl hp
  eq := by
    intro α _ a b
    exact Set.empty_definable_iff.mpr
      ⟨(Language.Term.var a).equal (Language.Term.var b), by ext; simp; rfl⟩
  proj := fun {_ _} _ _ {_} hp => Set.Definable.exists_of_finite hp
  E := E
  equiv := C.equiv
  defined := by
    intro α _ a b
    exact Set.Definable.preimage_comp (fun k : Bool => if k then b else a) C.defined
  tag := C.mark
  invariant := fun {_ _} e => C.mark_congr (fun _ _ inv => inv _ _ e)
  complete := fun {_ _} h => C.mark_congr h
  same := fun {_ _ _} h k => (C.mark_iff.mp h).trans (C.mark_iff.mp k).symm
  split := by
    intro α _ P hp s i
    by_cases h : s.Nonempty
    · obtain ⟨n,F,G,hF,hG,rct⟩ := C.separated i hp s h
      exact ⟨n,F,G,hF,hG,fun x c hc => rct x c (C.mark_iff.mp hc)⟩
    let e (a : α) : ↥(sᶜ) := ⟨a,fun ha => h ⟨a,ha⟩⟩
    refine ⟨1,fun _ _ => True, fun _ x => P (x ∘ e), fun _ => Set.definable_univ,
      fun _ => Set.Definable.preimage_comp e hp, fun x _ _ _ => ?_⟩
    exact ⟨fun hx => ⟨0,trivial,hx⟩,fun ⟨_,_,hx⟩ => hx⟩

end Chosen
end IU.Ch5
