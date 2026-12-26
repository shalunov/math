import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.WellFounded

/-!
# Well-foundedness of the ordinal-indexed term model

The countable-support step of §13.B.4, geo:card-l:initial. The language, structure
on the members of X, parameters and indiscernibles are inputs. Only the equality
and membership parts of the finite increasing-tuple type are used.
-/

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped Ordinal

universe u v l r p
noncomputable section

namespace IndiscernibleTerms

abbrev Index := (ω₁ : Ordinal.{u}).ToType

/-- Fixed parameter names occupy the right summand. -/
abbrev Terms (L : Language.{l, r}) (P : Type p) (a : Ordinal.{v}) :=
  L.Term (a.ToType ⊕ P)

/-- The type of any countable set of indices in its inherited order is below ω₁.
The two ordinal universes can differ. -/
def intoBank {a : Ordinal.{v}} (S : Set a.ToType) (h : S.Countable) :
    S ↪o Index.{u} := by
  have hlt : typeLT S < (ω₁ : Ordinal.{v}) :=
    Cardinal.lt_omega_iff_card_lt.mpr (Cardinal.lt_aleph_one_iff.mpr h.le_aleph0)
  have hle : Ordinal.lift.{u} (typeLT S) ≤
      Ordinal.lift.{v} (typeLT (ω₁ : Ordinal.{u}).ToType) := by
    rw [Ordinal.type_toType, Ordinal.lift_omega, Ordinal.lift_one, Ordinal.lift_le_omega_one]
    exact hlt.le
  exact (Classical.choice (Ordinal.lift_type_le.{v, u, 0}.mp hle)).toOrderEmbedding

/-- Extend the embedding to a total assignment for term realization.
The dummy index at unused variables is immaterial. -/
def place {a : Ordinal.{v}} (S : Set a.ToType) (h : S.Countable) :
    a.ToType → Index.{u} := by
  classical
  exact fun i => if hi : i ∈ S then intoBank S h ⟨i, hi⟩
    else Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩

theorem place_strict {a : Ordinal.{v}} (S : Set a.ToType) (h : S.Countable) :
    StrictMonoOn (place S h : a.ToType → Index.{u}) S := by
  intro i hi j hj hij
  simp only [place, dite_eq_left hi, dite_eq_left hj]
  exact (intoBank S h).strictMono (show (⟨i, hi⟩ : S) < ⟨j, hj⟩ from hij)

/-- One bank in an actual first-order structure. The symmetry hypothesis is
only about two finite increasing tuples, with the very same parameters. -/
structure Bank (L : Language.{l, r}) (X : ZFSet.{u}) [L.Structure ↥X] (P : Type p) where
  mem : L.Relations 2
  actual : ∀ x y : X, RelMap mem ![x, y] ↔ x.val ∈ y.val
  param : P → X
  point : Index.{u} ↪ X
  indisc : ∀ {n : ℕ} (f g : Fin n → Index.{u}), StrictMono f → StrictMono g →
    ∀ s t : L.Term (Fin n ⊕ P),
      ((s.equal t).Realize (Sum.elim (point ∘ f) param) ↔
       (s.equal t).Realize (Sum.elim (point ∘ g) param)) ∧
      ((mem.formula₂ s t).Realize (Sum.elim (point ∘ f) param) ↔
       (mem.formula₂ s t).Realize (Sum.elim (point ∘ g) param))

namespace Bank

variable {L : Language.{l, r}} {X : ZFSet.{u}} [L.Structure ↥X] {P : Type p}
  (B : Bank L X P) {a : Ordinal.{v}}

def eval (f : a.ToType → Index.{u}) (t : Terms L P a) : X :=
  t.realize (Sum.elim (B.point ∘ f) B.param)

/-- Sort a common finite support, then replace each generator by its position.
This operation does not depend on the placement into the bank. -/
def number (U : Finset a.ToType) (t : Terms L P a) (ht : t.varFinsetLeft ⊆ U) :
    L.Term (Fin U.card ⊕ P) :=
  t.restrictVarLeft fun i => (U.orderIsoOfFin rfl).symm ⟨i.val, ht i.property⟩

theorem eval_number (U : Finset a.ToType) (t : Terms L P a) (ht : t.varFinsetLeft ⊆ U)
    (f : a.ToType → Index.{u}) :
    (number U t ht).realize
      (Sum.elim (B.point ∘ fun i => f (U.orderIsoOfFin rfl i)) B.param) = B.eval f t := by
  unfold number eval
  apply Term.realize_restrictVarLeft (B.point ∘ f)
  intro i
  simp only [Sum.elim_inl, Function.comp_apply, OrderIso.apply_symm_apply]

/-- Both atomic reads are independent of the placement on the union of supports. -/
theorem independent (s t : Terms L P a) (f g : a.ToType → Index.{u})
    (hf : StrictMonoOn f ↑(s.varFinsetLeft ∪ t.varFinsetLeft))
    (hg : StrictMonoOn g ↑(s.varFinsetLeft ∪ t.varFinsetLeft)) :
    (B.eval f s = B.eval f t ↔ B.eval g s = B.eval g t) ∧
    ((B.eval f s).val ∈ (B.eval f t).val ↔ (B.eval g s).val ∈ (B.eval g t).val) := by
  let U := s.varFinsetLeft ∪ t.varFinsetLeft
  have inc (k : a.ToType → Index.{u}) (hk : StrictMonoOn k ↑U) :
      StrictMono (fun i : Fin U.card => k (U.orderIsoOfFin rfl i)) :=
    fun i j hij => hk (U.orderIsoOfFin rfl i).property (U.orderIsoOfFin rfl j).property
      ((U.orderIsoOfFin rfl).strictMono hij)
  have h := B.indisc _ _ (inc f hf) (inc g hg)
    (number U s Finset.subset_union_left) (number U t Finset.subset_union_right)
  simp only [Formula.realize_equal, Formula.realize_rel₂, B.actual, B.eval_number] at h
  exact h

/-- Choose a placement using just the finite union needed for one atom. -/
def pairPlacement (s t : Terms L P a) : a.ToType → Index.{u} :=
  place _ (s.varFinsetLeft ∪ t.varFinsetLeft).countable_toSet

def readEq (s t : Terms L P a) : Prop :=
  B.eval (pairPlacement s t) s = B.eval (pairPlacement s t) t

def readMem (s t : Terms L P a) : Prop :=
  (B.eval (pairPlacement s t) s).val ∈ (B.eval (pairPlacement s t) t).val

/-- One assignment works simultaneously for every pair in a countable family. -/
theorem simultaneous {ι : Type*} [Countable ι] (t : ι → Terms L P a) :
    ∃ f : a.ToType → Index.{u},
      StrictMonoOn f (⋃ i, ((t i).varFinsetLeft : Set a.ToType)) ∧
      ∀ i j, (B.readEq (t i) (t j) ↔ B.eval f (t i) = B.eval f (t j)) ∧
        (B.readMem (t i) (t j) ↔ (B.eval f (t i)).val ∈ (B.eval f (t j)).val) := by
  let S := ⋃ i, ((t i).varFinsetLeft : Set a.ToType)
  have hS : S.Countable := Set.countable_iUnion fun i => (t i).varFinsetLeft.countable_toSet
  have hf := place_strict.{u, v} S hS
  refine ⟨place S hS, hf, fun i j => B.independent (t i) (t j) _ _ (place_strict _ _) ?_⟩
  have sub : ↑((t i).varFinsetLeft ∪ (t j).varFinsetLeft) ⊆ S := by
    rw [Finset.coe_union]
    have incl (k : ι) : ((t k).varFinsetLeft : Set a.ToType) ⊆ S :=
      Set.subset_iUnion (fun k => ((t k).varFinsetLeft : Set a.ToType)) k
    exact Set.union_subset (incl i) (incl j)
  exact fun _ hx _ hy hxy => hf (sub hx) (sub hy) hxy

/-- Equality of terms, with transitivity checked on one common finite support. -/
def termSetoid (a : Ordinal.{v}) : Setoid (Terms L P a) where
  r := B.readEq
  iseqv := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro x y h
      obtain ⟨f, -, H⟩ := B.simultaneous ![x, y]
      exact (H 1 0).1.mpr ((H 0 1).1.mp h).symm
    · intro x y z hxy hyz
      obtain ⟨f, -, H⟩ := B.simultaneous ![x, y, z]
      exact (H 0 2).1.mpr (((H 0 1).1.mp hxy).trans ((H 1 2).1.mp hyz))

theorem readMem_congr (x y x' y' : Terms L P a) (hx : B.readEq x x') (hy : B.readEq y y') :
    B.readMem x y ↔ B.readMem x' y' := by
  obtain ⟨f, -, H⟩ := B.simultaneous ![x, y, x', y']
  have ex : B.eval f x = B.eval f x' := (H 0 2).1.mp hx
  have ey : B.eval f y = B.eval f y' := (H 1 3).1.mp hy
  have h : B.readMem x y ↔ (B.eval f x).val ∈ (B.eval f y).val := (H 0 1).2
  rw [ex, ey] at h
  exact h.trans (H 2 3).2.symm

abbrev Model (a : Ordinal.{v}) := Quotient (B.termSetoid a)

def Mem (a : Ordinal.{v}) : B.Model a → B.Model a → Prop :=
  Quotient.lift₂ B.readMem fun x y x' y' hx hy => propext (B.readMem_congr x y x' y' hx hy)

theorem eq_iff (s t : Terms L P a) :
    Quotient.mk (B.termSetoid a) s = Quotient.mk (B.termSetoid a) t ↔ B.readEq s t :=
  Quotient.eq

theorem mem_iff (s t : Terms L P a) :
    B.Mem a (Quotient.mk _ s) (Quotient.mk _ t) ↔ B.readMem s t :=
  Iff.rfl

end Bank
end IndiscernibleTerms

open IndiscernibleTerms

/-- The well-foundedness check of §13.B.4 for every target ordinal order type. -/
theorem IUActualIndiscernibleTermWellFounded {L : Language.{l, r}} {X : ZFSet.{u}}
    [L.Structure ↥X] {P : Type p} (B : Bank L X P) (a : Ordinal.{v}) :
    WellFounded (B.Mem a) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨q, hq⟩
  let t := fun n => (q n).out
  obtain ⟨f, -, H⟩ := B.simultaneous t
  apply (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false
  refine ⟨fun n => (B.eval f (t n)).val, fun n => (H (n + 1) n).2.mp ?_⟩
  rw [← B.mem_iff]
  simpa only [t, Quotient.out_eq] using hq n

end
end IU.CardinalFoundation
