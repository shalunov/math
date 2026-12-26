import IUActualIndiscernibleTermWellFounded
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Named ordinals and the predicate on the bound

The last part of §13.B.4, geo:card-l:initial, lines 3612–3616.
All classes and membership statements use the original bank's quotient.
-/

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open IndiscernibleTerms

universe u v l r p
noncomputable section

variable {L : Language.{l, r}} {X : ZFSet.{u}} [L.Structure ↥X] {P : Type p}
  (B : Bank L X P) {a : Ordinal.{v}} {γ : Ordinal.{u}}

namespace IndiscernibleTerms.Bank

/-- The class of an original parameter, in the right summand of the syntax. -/
def named (a : Ordinal.{v}) (b : P) : B.Model a :=
  Quotient.mk (B.termSetoid a) (.var (.inr b))

/-- A single placement for t works for comparison with *every* name. -/
theorem read_named (t : Terms L P a) (f : a.ToType → Index.{u})
    (hf : StrictMonoOn f ↑t.varFinsetLeft) (b : P) :
    (Quotient.mk (B.termSetoid a) t = B.named a b ↔ B.eval f t = B.param b) ∧
    (B.Mem a (Quotient.mk _ t) (B.named a b) ↔ (B.eval f t).val ∈ (B.param b).val) := by
  unfold named
  rw [B.eq_iff, B.mem_iff]
  exact B.independent t (.var (.inr b)) (pairPlacement t (.var (.inr b))) f
    (place_strict _ _) (by simpa using hf)

theorem mem_named_iff (β : P) (name : γ.ToType → P)
    (hβ : (B.param β).val = γ.toZFSet)
    (hn : ∀ ξ, (B.param (name ξ)).val = (ξ : Ordinal).toZFSet) (q : B.Model a) :
    B.Mem a q (B.named a β) ↔ ∃! ξ, B.named a (name ξ) = q := by
  induction q using Quotient.inductionOn with
  | _ t =>
    let f : a.ToType → Index.{u} := place _ t.varFinsetLeft.countable_toSet
    have read := B.read_named t f (place_strict _ _)
    rw [(read β).2, hβ, Ordinal.mem_toZFSet_iff]
    have eqn (ξ : γ.ToType) : B.named a (name ξ) = Quotient.mk _ t ↔
        (ξ : Ordinal).toZFSet = (B.eval f t).val := by
      rw [eq_comm, (read _).1, ← Subtype.val_inj, hn, eq_comm]
    constructor
    · rintro ⟨δ, hδ, hd⟩
      let ξ : γ.ToType := Ordinal.ToType.mk ⟨δ, hδ⟩
      have hx : (ξ : Ordinal).toZFSet = (B.eval f t).val := by
        change (Ordinal.ToType.mk.symm ξ).val.toZFSet = _
        simpa only [ξ, OrderIso.symm_apply_apply] using hd
      refine ⟨ξ, (eqn ξ).2 hx, fun η hη => ?_⟩
      exact (@Ordinal.ToType.mk γ).symm.injective
        (Subtype.ext (Ordinal.toZFSet_injective (((eqn η).1 hη).trans hx.symm)))
    · rintro ⟨ξ, hξ, -⟩
      exact ⟨ξ, ξ.toOrd.property, (eqn ξ).1 hξ⟩

theorem named_mem_bound (a : Ordinal.{v}) (β : P) (name : γ.ToType → P)
    (hβ : (B.param β).val = γ.toZFSet)
    (hn : ∀ ξ, (B.param (name ξ)).val = (ξ : Ordinal).toZFSet) (ξ : γ.ToType) :
    B.Mem a (B.named a (name ξ)) (B.named a β) := by
  change (B.param (name ξ)).val ∈ (B.param β).val
  rw [hn, hβ, Ordinal.toZFSet_mem_toZFSet_iff]
  exact ξ.toOrd.property

theorem named_mem_named (a : Ordinal.{v}) (name : γ.ToType → P)
    (hn : ∀ ξ, (B.param (name ξ)).val = (ξ : Ordinal).toZFSet) (ξ η : γ.ToType) :
    B.Mem a (B.named a (name ξ)) (B.named a (name η)) ↔ ξ < η := by
  change (B.param (name ξ)).val ∈ (B.param (name η)).val ↔ _
  rw [hn, hn, Ordinal.toZFSet_mem_toZFSet_iff]
  exact (@Ordinal.ToType.mk γ).symm.lt_iff_lt

/-- Even without names for any smaller ordinals, the named zero has no members. -/
theorem not_mem_named_zero (β : P) (hβ : (B.param β).val = (0 : Ordinal.{u}).toZFSet)
    (q : B.Model a) : ¬ B.Mem a q (B.named a β) := by
  induction q using Quotient.inductionOn with
  | _ t =>
    rw [(B.read_named t _ (place_strict _ t.varFinsetLeft.countable_toSet) β).2, hβ,
      Ordinal.toZFSet_zero]
    exact ZFSet.notMem_empty _

/-- Just the additional unary atom on the same bank and parameters. -/
structure Unary (A : ZFSet.{u}) where
  symbol : L.Relations 1
  actual : ∀ x : X, RelMap symbol ![x] ↔ x.val ∈ A
  indisc : ∀ {n : ℕ} (f g : Fin n → Index.{u}), StrictMono f → StrictMono g →
    ∀ t : L.Term (Fin n ⊕ P),
      (symbol.formula₁ t).Realize (Sum.elim (B.point ∘ f) B.param) ↔
      (symbol.formula₁ t).Realize (Sum.elim (B.point ∘ g) B.param)

namespace Unary

variable {B} {A : ZFSet.{u}} (U : B.Unary A)

theorem independent (t : Terms L P a) (f g : a.ToType → Index.{u})
    (hf : StrictMonoOn f ↑t.varFinsetLeft) (hg : StrictMonoOn g ↑t.varFinsetLeft) :
    RelMap U.symbol ![B.eval f t] ↔ RelMap U.symbol ![B.eval g t] := by
  let S := t.varFinsetLeft
  have inc (k : a.ToType → Index.{u}) (hk : StrictMonoOn k ↑S) :
      StrictMono (fun i : Fin S.card => k (S.orderIsoOfFin rfl i)) :=
    fun i j hij => hk (S.orderIsoOfFin rfl i).property (S.orderIsoOfFin rfl j).property
      ((S.orderIsoOfFin rfl).strictMono hij)
  have h := U.indisc _ _ (inc f hf) (inc g hg) (number S t (Finset.Subset.refl _))
  simp only [Formula.realize_rel₁, B.eval_number] at h
  exact h

def read (t : Terms L P a) : Prop :=
  RelMap U.symbol ![B.eval (place _ t.varFinsetLeft.countable_toSet) t]

theorem read_iff (t : Terms L P a) (f : a.ToType → Index.{u})
    (hf : StrictMonoOn f ↑t.varFinsetLeft) :
    U.read t ↔ (B.eval f t).val ∈ A :=
  (U.independent t _ f (place_strict _ t.varFinsetLeft.countable_toSet) hf).trans (U.actual _)

/-- Transport both atomic reads to the placement used by the existing equality. -/
theorem read_congr (s t : Terms L P a) (h : B.readEq s t) : U.read s ↔ U.read t := by
  let f : a.ToType → Index.{u} := pairPlacement s t
  have hf : StrictMonoOn f ↑(s.varFinsetLeft ∪ t.varFinsetLeft) := place_strict _ _
  have hs : StrictMonoOn f ↑s.varFinsetLeft :=
    fun _ hi _ hj hij => hf (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj) hij
  have ht : StrictMonoOn f ↑t.varFinsetLeft :=
    fun _ hi _ hj hij => hf (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hj) hij
  change B.eval f s = B.eval f t at h
  rw [U.read_iff s f hs, U.read_iff t f ht, h]

/-- The predicate on all term classes, defined before choosing any bound. -/
def Pred (a : Ordinal.{v}) : B.Model a → Prop :=
  Quotient.lift U.read fun s t h => propext (U.read_congr s t h)

theorem pred_mk (t : Terms L P a) (f : a.ToType → Index.{u})
    (hf : StrictMonoOn f ↑t.varFinsetLeft) :
    U.Pred a (Quotient.mk _ t) ↔ (B.eval f t).val ∈ A :=
  U.read_iff t f hf

theorem pred_named (a : Ordinal.{v}) (b : P) :
    U.Pred a (B.named a b) ↔ (B.param b).val ∈ A :=
  U.actual (B.param b)

end Unary
end IndiscernibleTerms.Bank

/-- Exactly the named ordinals lie below the bound, in their original order,
with the actual predicate on every member. -/
theorem IUActualIndiscernibleNamedBoundReadback (a : Ordinal.{v}) (β : P)
    (name : γ.ToType → P) (hβ : (B.param β).val = γ.toZFSet)
    (hn : ∀ ξ, (B.param (name ξ)).val = (ξ : Ordinal).toZFSet)
    {A : ZFSet.{u}} (U : B.Unary A) :
    (∀ q, B.Mem a q (B.named a β) ↔ ∃! ξ, B.named a (name ξ) = q) ∧
    (∀ ξ, B.Mem a (B.named a (name ξ)) (B.named a β)) ∧
    (∀ ξ η, B.Mem a (B.named a (name ξ)) (B.named a (name η)) ↔ ξ < η) ∧
    (∀ ξ, U.Pred a (B.named a (name ξ)) ↔ (ξ : Ordinal).toZFSet ∈ A) ∧
    (∀ q, B.Mem a q (B.named a β) → ∃! ξ, B.named a (name ξ) = q ∧
      (U.Pred a q ↔ (ξ : Ordinal).toZFSet ∈ A)) := by
  have pred (ξ : γ.ToType) : U.Pred a (B.named a (name ξ)) ↔ (ξ : Ordinal).toZFSet ∈ A := by
    rw [U.pred_named, hn]
  refine ⟨B.mem_named_iff β name hβ hn, B.named_mem_bound a β name hβ hn,
    B.named_mem_named a name hn, pred, ?_⟩
  intro q hq
  obtain ⟨ξ, hx, unique⟩ := (B.mem_named_iff β name hβ hn q).mp hq
  exact ⟨ξ, ⟨hx, hx ▸ pred ξ⟩, fun η hη => unique η hη.1⟩

end
end IU.CardinalFoundation
