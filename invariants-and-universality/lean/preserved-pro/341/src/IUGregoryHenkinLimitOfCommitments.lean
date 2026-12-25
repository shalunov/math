import IUGregoryCountableElementaryHulls
import Mathlib.Order.Filter.Basic

open Set Function Filter
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

/-- Each provisional model is genuine, but its carrier and assignment
of the old names may vary with the stage. The final carrier is D. -/
structure HenkinReadings (I : Type v) (D : Type u) where
  carrier : I → Type w
  tape : ∀ i, RelationTape (carrier i)
  names : ∀ i, D → carrier i

namespace HenkinReadings

variable {I : Type v} {D : Type u} (H : HenkinReadings.{u,v,w} I D) (F : Filter I)

def truth {n : ℕ} (p : Formula n) (t : Fin n → D) : Prop :=
  ∀ᶠ i in F, p.realize (H.tape i) (H.names i ∘ t)

def falsehood {n : ℕ} (p : Formula n) (t : Fin n → D) : Prop :=
  ∀ᶠ i in F, ¬ p.realize (H.tape i) (H.names i ∘ t)

def finalTape : RelationTape D :=
  fun k l t => ∀ᶠ i in F, H.tape i k l (H.names i ∘ t)

/-- These are eventual decision and the two witness scheduling demands,
not a Tarski table or a model asserted in advance. Failed conjunctions
have a named conjunct; true existentials have a fixed name. -/
structure Coherent (P : SubformulaFragment) : Prop where
  equality : ∀ a b : D, (∀ᶠ i in F, H.names i a=H.names i b) ↔ a=b
  decision : ∀ n (p : Formula n), p ∈ P.formulas n → ∀ t,
    H.truth F p t ∨ H.falsehood F p t
  failedConjunction : ∀ n (ps : ℕ → Formula n), .conjunction ps ∈ P.formulas n → ∀ t,
    H.falsehood F (.conjunction ps) t → ∃ j, H.falsehood F (ps j) t
  existentialWitness : ∀ n (p : Formula (n+1)), .existsOne p ∈ P.formulas n → ∀ t,
    H.truth F (.existsOne p) t → ∃ a : D, H.truth F p (Fin.snoc t a)

private theorem no_conflict [NeBot F] {n : ℕ} {p : Formula n} {t : Fin n → D}
    (pT : H.truth F p t) (pF : H.falsehood F p t) : False := by
  obtain ⟨i,hi,hni⟩ := (pT.and pF).exists
  exact hni hi

/-- Actual Tarski completion at the end of the commitment construction.
The two witness requirements are the work needed for nested infinitary
syntax; mere finite satisfiability is not substituted for them. -/
theorem realize_finalTape_iff_truth [NeBot F] (P : SubformulaFragment)
    (hc : H.Coherent F P) {n : ℕ} (p : Formula n) (hp : p ∈ P.formulas n) (t : Fin n → D) :
    p.realize (H.finalTape F) t ↔ H.truth F p t := by
  induction p with
  | equal a b => exact (hc.equality (t a) (t b)).symm
  | relation l s => rfl
  | neg p ih =>
    change (¬ p.realize (H.finalTape F) t) ↔ H.falsehood F p t
    rw [ih (P.of_neg hp)]
    exact ⟨fun h => (hc.decision _ p (P.of_neg hp) t).resolve_left h,
      fun h ht => H.no_conflict F ht h⟩
  | conjunction ps ih =>
    constructor
    · intro h
      rcases hc.decision _ (.conjunction ps) hp t with ht|hn
      · exact ht
      · obtain ⟨j,hj⟩ := hc.failedConjunction _ ps hp t hn
        exact False.elim (H.no_conflict F ((ih j (P.of_conjunction hp j) t).mp (h j)) hj)
    · intro ht j
      apply (ih j (P.of_conjunction hp j) t).mpr
      exact ht.mono (fun _ h => h j)
  | existsOne p ih =>
    have hp' := P.of_exists hp
    constructor
    · rintro ⟨a,ha⟩
      have q := (ih hp' (Fin.snoc t a)).mp ha
      refine q.mono (fun i h => ⟨H.names i a,?_⟩)
      have e : H.names i ∘ Fin.snoc t a = Fin.snoc (H.names i ∘ t) (H.names i a) := by
        funext k
        refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [Function.comp_apply]
      exact e ▸ h
    · intro ht
      obtain ⟨a,ha⟩ := hc.existentialWitness _ p hp t ht
      exact ⟨a,(ih hp' (Fin.snoc t a)).mpr ha⟩

end HenkinReadings
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.HenkinReadings.realize_finalTape_iff_truth
