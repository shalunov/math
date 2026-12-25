import IUGregoryCanonicalFragmentLanguageCore
import Mathlib.Data.Set.Countable

open Set Function
open scoped Classical

universe u

namespace InvariantsUniversality.GregoryFragment

/-- A countable collection of actual formulas of each arity, closed under
the subformula operations used by Tarski satisfaction. -/
structure SubformulaFragment where
  formulas : (n : ℕ) → Set (Formula n)
  countable : ∀ n, (formulas n).Countable
  of_neg : ∀ {n : ℕ} {p : Formula n}, Formula.neg p ∈ formulas n → p ∈ formulas n
  of_conjunction : ∀ {n : ℕ} {ps : ℕ → Formula n},
    Formula.conjunction ps ∈ formulas n → ∀ j, ps j ∈ formulas n
  of_exists : ∀ {n : ℕ} {p : Formula (n+1)},
    Formula.existsOne p ∈ formulas n → p ∈ formulas (n+1)

def RelationTape.restrict {D : Type u} (R : RelationTape D) (S : Set D) : RelationTape S :=
  fun k l t => R k l (Subtype.val ∘ t)

def SubformulaFragment.elementaryIn {D : Type u} (P : SubformulaFragment)
    (R : RelationTape D) (S : Set D) : Prop :=
  ∀ n (p : Formula n), p ∈ P.formulas n → ∀ t : Fin n → S,
    p.realize (R.restrict S) t ↔ p.realize R (Subtype.val ∘ t)

noncomputable def chooseWitness {D : Type u} [Nonempty D] (R : RelationTape D)
    {n : ℕ} (p : Formula (n+1)) (t : Fin n → D) : D :=
  if h : ∃ a, p.realize R (Fin.snoc t a) then h.choose else Classical.choice ‹Nonempty D›

theorem chooseWitness_spec {D : Type u} [Nonempty D] (R : RelationTape D)
    {n : ℕ} (p : Formula (n+1)) (t : Fin n → D) (h : ∃ a, p.realize R (Fin.snoc t a)) :
    p.realize R (Fin.snoc t (chooseWitness R p t)) := by
  simpa only [chooseWitness,dite_eq_left h] using h.choose_spec

def goodWitnessClosed {D : Type u} [Nonempty D] (P : SubformulaFragment)
    (R : RelationTape D) (S : Set D) : Prop :=
  ∀ n (p : Formula (n+1)), p ∈ P.formulas (n+1) → ∀ t : Fin n → S,
    chooseWitness R p (Subtype.val ∘ t) ∈ S

theorem elementary_of_witnessClosed {D : Type u} [Nonempty D]
    (P : SubformulaFragment) (R : RelationTape D) (S : Set D)
    (hS : goodWitnessClosed P R S) : P.elementaryIn R S := by
  intro n p hp t
  induction p with
  | equal i j => exact ⟨congrArg Subtype.val,fun h=>Subtype.ext h⟩
  | relation l e => rfl
  | neg p ih => exact not_congr (ih (P.of_neg hp) t)
  | conjunction ps ih => exact forall_congr' (fun j => ih j (P.of_conjunction hp j) t)
  | existsOne p ih =>
    have cs (a : S) : Subtype.val ∘ Fin.snoc t a =
        Fin.snoc (Subtype.val ∘ t) a.val := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simp [Function.comp_apply]
      · simp [Function.comp_apply]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a.val,cs a ▸ (ih (P.of_exists hp) _).mp ha⟩
    · intro ha
      let d := chooseWitness R p (Subtype.val ∘ t)
      let a : S := ⟨d,hS _ p (P.of_exists hp) t⟩
      exact ⟨a,(ih (P.of_exists hp) _).mpr ((cs a).symm ▸ chooseWitness_spec R p _ ha)⟩

def witnessClosureStep {D : Type u} [Nonempty D] (P : SubformulaFragment)
    (R : RelationTape D) (S : Set D) : Set D :=
  S ∪ ⋃ n : ℕ, ⋃ p : P.formulas (n+1), range
    (fun t : Fin n → S => chooseWitness R p.val (Subtype.val ∘ t))

theorem witnessClosureStep_countable {D : Type u} [Nonempty D] (P : SubformulaFragment)
    (R : RelationTape D) {S : Set D} (hS : S.Countable) :
    (witnessClosureStep P R S).Countable := by
  let : Countable S := hS.to_subtype
  apply hS.union
  apply countable_iUnion
  intro n
  let : Countable (P.formulas (n+1)) := (P.countable _).to_subtype
  exact countable_iUnion (fun _ => countable_range _)

theorem countable_elementary_fragment_hull {D : Type u} [Nonempty D]
    (P : SubformulaFragment) (R : RelationTape D) {S : Set D} (hS : S.Countable) :
    ∃ T : Set D, S ⊆ T ∧ T.Countable ∧ P.elementaryIn R T := by
  let A : ℕ → Set D := Nat.rec S fun _ Q => witnessClosureStep P R Q
  have hA (n : ℕ) : (A n).Countable := by
    induction n with
    | zero => exact hS
    | succ n ih => exact witnessClosureStep_countable P R ih
  have hm : Monotone A := monotone_nat_of_le_succ fun n _ hx => by
    exact Or.inl hx
  let T := ⋃ n, A n
  refine ⟨T,fun x hx=>mem_iUnion.mpr ⟨0,hx⟩,countable_iUnion hA,
    elementary_of_witnessClosed P R T ?_⟩
  intro n p hp t
  have ex (i : Fin n) : ∃ j, (t i).val ∈ A j := mem_iUnion.mp (t i).property
  choose stage hs using ex
  let N := Finset.univ.sup stage
  let w : Fin n → A N := fun i => ⟨(t i).val,hm
    (Finset.le_sup (f:=stage) (Finset.mem_univ i)) (hs i)⟩
  apply mem_iUnion.mpr
  refine ⟨N+1,Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨p,hp⟩,?_⟩⟩)⟩
  exact ⟨w,rfl⟩

/-- One direction of the uncountable-model test is constructive: starting
from an uncountable actual model, the two countable hulls properly extend
one another and agree on every old finite tuple in the whole fragment.
The converse (the substantive Gregory direction) is not asserted here. -/
theorem proper_countable_elementary_pair_of_uncountable {D : Type u} [Nonempty D]
    (P : SubformulaFragment) (R : RelationTape D) (hD : ¬ Countable D) :
    ∃ S T : Set D, ∃ h : S ⊆ T, S ≠ T ∧ S.Countable ∧ T.Countable ∧
      P.elementaryIn R S ∧ P.elementaryIn R T ∧
      ∀ n (p : Formula n), p ∈ P.formulas n → ∀ t : Fin n → S,
        p.realize (R.restrict S) t ↔ p.realize (R.restrict T) (fun i=>⟨(t i).val,h (t i).property⟩) := by
  obtain ⟨S,_,cS,eS⟩ := countable_elementary_fragment_hull P R (S:=∅) countable_empty
  have hn : S ≠ univ := fun e => hD (countable_univ_iff.mp (e ▸ cS))
  obtain ⟨x,hx⟩ := nonempty_compl.mpr hn
  obtain ⟨T,hT,cT,eT⟩ := countable_elementary_fragment_hull P R (S:=insert x S) (cS.insert x)
  have hST : S ⊆ T := fun y hy => hT (Or.inr hy)
  have hne : S ≠ T := fun e => hx (e.symm ▸ hT (Or.inl rfl))
  exact ⟨S,T,hST,hne,cS,cT,eS,eT,fun n p hp t =>
    (eS n p hp t).trans (eT n p hp (fun i=>⟨(t i).val,hST (t i).property⟩)).symm⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.countable_elementary_fragment_hull
#print axioms InvariantsUniversality.GregoryFragment.proper_countable_elementary_pair_of_uncountable
