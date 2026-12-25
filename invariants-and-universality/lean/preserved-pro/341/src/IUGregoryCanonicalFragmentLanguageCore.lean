import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open Set Function
open scoped Classical

universe u v

namespace InvariantsUniversality.GregoryFragment

/-- The relational countable infinitary language. Quantification binds
a single fresh variable, and each formula has finitely many free slots. -/
inductive Formula : ℕ → Type
  | equal {n : ℕ} : Fin n → Fin n → Formula n
  | relation {n k : ℕ} : ℕ → (Fin k → Fin n) → Formula n
  | neg {n : ℕ} : Formula n → Formula n
  | conjunction {n : ℕ} : (ℕ → Formula n) → Formula n
  | existsOne {n : ℕ} : Formula (n + 1) → Formula n

abbrev RelationTape (D : Type u) := (k : ℕ) → ℕ → (Fin k → D) → Prop

/-- Actual satisfaction, on arbitrary carriers, not only on an enumeration
or a syntax code that might be ill founded. -/
def Formula.realize {D : Type u} (R : RelationTape D) :
    {n : ℕ} → Formula n → (Fin n → D) → Prop
  | _, .equal i j, t => t i = t j
  | _, .relation l e, t => R _ l (t ∘ e)
  | _, .neg p, t => ¬ p.realize R t
  | _, .conjunction ps, t => ∀ i, (ps i).realize R t
  | _, .existsOne p, t => ∃ a : D, p.realize R (Fin.snoc t a)

theorem Formula.realize_iff_of_surjective {D : Type u} {E : Type v}
    (R : RelationTape D) (S : RelationTape E) (g : D → E)
    (hg : Surjective g) (heq : ∀ x y, x = y ↔ g x = g y)
    (hR : ∀ k l t, R k l t ↔ S k l (g ∘ t))
    {n : ℕ} (p : Formula n) (t : Fin n → D) :
    p.realize R t ↔ p.realize S (g ∘ t) := by
  induction p with
  | equal i j => exact heq (t i) (t j)
  | relation l e => exact hR _ l (t ∘ e)
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih =>
    exact forall_congr' (fun i => ih i t)
  | existsOne p ih =>
    have hs (a : D) : g ∘ Fin.snoc t a = Fin.snoc (g ∘ t) (g a) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Function.comp_def]
      · simp [Function.comp_def]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨g a,hs a ▸ (ih _).mp ha⟩
    · rintro ⟨b,hb⟩
      obtain ⟨a,rfl⟩ := hg b
      exact ⟨a,(ih _).mpr (hs a ▸ hb)⟩

/-- Borel satisfaction for a fixed countable infinitary formula and a
varying countably enumerated structure. The index equality need not be
actual domain equality (e.g. a list with repeats). -/
def indexedRealize {Z : Type u} (Q : Z → ℕ → ℕ → Prop)
    (R : Z → RelationTape ℕ) : {n : ℕ} → Formula n → Z → (Fin n → ℕ) → Prop
  | _, .equal i j, z, t => Q z (t i) (t j)
  | _, .relation l e, z, t => R z _ l (t ∘ e)
  | _, .neg p, z, t => ¬ indexedRealize Q R p z t
  | _, .conjunction ps, z, t => ∀ i, indexedRealize Q R (ps i) z t
  | _, .existsOne p, z, t => ∃ a, indexedRealize Q R p z (Fin.snoc t a)

theorem indexedRealize_borel {Z : Type u} [MeasurableSpace Z]
    {Q : Z → ℕ → ℕ → Prop} {R : Z → RelationTape ℕ}
    (hQ : ∀ i j, MeasurableSet {z | Q z i j})
    (hR : ∀ k l t, MeasurableSet {z | R z k l t})
    {n : ℕ} (p : Formula n) (t : Fin n → ℕ) :
    MeasurableSet {z | indexedRealize Q R p z t} := by
  induction p with
  | equal i j => exact hQ (t i) (t j)
  | relation l e => exact hR _ l (t ∘ e)
  | neg p ih => exact (ih t).compl
  | conjunction ps ih =>
    rw [show {z | indexedRealize Q R (.conjunction ps) z t} =
      ⋂ i, {z | indexedRealize Q R (ps i) z t} by ext z; simp [indexedRealize]]
    exact MeasurableSet.iInter (fun i => ih i t)
  | existsOne p ih =>
    rw [show {z | indexedRealize Q R (.existsOne p) z t} =
      ⋃ a, {z | indexedRealize Q R p z (Fin.snoc t a)} by ext z; simp [indexedRealize]]
    exact MeasurableSet.iUnion (fun a => ih (Fin.snoc t a))

theorem indexedRealize_iff_of_surjective {Z : Type u} {D : Type v}
    (Q : Z → ℕ → ℕ → Prop) (R : Z → RelationTape ℕ)
    (z : Z) (S : RelationTape D) (g : ℕ → D) (hg : Surjective g)
    (heq : ∀ i j, Q z i j ↔ g i = g j)
    (hR : ∀ k l t, R z k l t ↔ S k l (g ∘ t))
    {n : ℕ} (p : Formula n) (t : Fin n → ℕ) :
    indexedRealize Q R p z t ↔ p.realize S (g ∘ t) := by
  induction p with
  | equal i j => exact heq (t i) (t j)
  | relation l e => exact hR _ l (t ∘ e)
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun i => ih i t)
  | existsOne p ih =>
    have hs (a : ℕ) : g ∘ Fin.snoc t a = Fin.snoc (g ∘ t) (g a) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Function.comp_def]
      · simp [Function.comp_def]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨g a,hs a ▸ (ih _).mp ha⟩
    · rintro ⟨b,hb⟩
      obtain ⟨a,rfl⟩ := hg b
      exact ⟨a,(ih _).mpr (hs a ▸ hb)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_iff_of_surjective
#print axioms InvariantsUniversality.GregoryFragment.indexedRealize_borel
#print axioms InvariantsUniversality.GregoryFragment.indexedRealize_iff_of_surjective
