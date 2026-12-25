import IUGregoryFragmentRelativization
import IUGregoryCanonicalFormulaAllOne

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

def Formula.truthF {n : ℕ} : Formula n :=
  let a : Formula n := .relation (k:=0) 0 Fin.elim0
  (a.gAnd a.neg).neg

theorem Formula.realize_truthF {D : Type u} (R : RelationTape D) {n : ℕ} (t : Fin n → D) :
    (Formula.truthF (n:=n)).realize R t := by
  simp only [Formula.truthF,Formula.realize,Formula.realize_gAnd]
  exact fun h => h.2 h.1

def Formula.markAll (n : ℕ) : Formula n :=
  .conjunction (fun i => if hi : i<n then .mark ⟨i,hi⟩ else .truthF)

theorem Formula.realize_markAll {D : Type u} (R : RelationTape D) (S : Set D)
    {n : ℕ} (t : Fin n → D) :
    (Formula.markAll n).realize (R.marked S) t ↔ ∀ i, t i ∈ S := by
  change (∀ j : ℕ, (if h : j<n then Formula.mark ⟨j,h⟩ else .truthF).realize (R.marked S) t) ↔ _
  constructor
  · intro h i
    have hi := h i.val
    rw [dite_eq_left i.isLt] at hi
    exact (Formula.realize_mark R S i t).mp hi
  · intro h j
    split
    · rename_i hj
      exact (Formula.realize_mark R S ⟨j,hj⟩ t).mpr (h ⟨j,hj⟩)
    · exact Formula.realize_truthF (R.marked S) t

def Formula.universalClosure : {n : ℕ} → Formula n → Formula 0
  | 0,p => p
  | _+1,p => universalClosure p.allOne

theorem Formula.realize_universalClosure {D : Type u} (R : RelationTape D) {n : ℕ}
    (p : Formula n) :
    p.universalClosure.realize R Fin.elim0 ↔ ∀ t, p.realize R t := by
  induction n with
  | zero =>
    change p.realize R Fin.elim0 ↔ _
    exact ⟨fun h t => (Subsingleton.elim Fin.elim0 t) ▸ h,fun h => h _⟩
  | succ n ih =>
    change p.allOne.universalClosure.realize R Fin.elim0 ↔ _
    rw [ih]
    simp only [Formula.realize_allOne]
    constructor
    · intro h t
      have e : Fin.snoc (t ∘ Fin.castSucc) (t (Fin.last n)) = t := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_apply]
      exact e ▸ h (t ∘ Fin.castSucc) (t (Fin.last n))
    · exact fun h t a => h (Fin.snoc t a)

/-- Each actual fragment formula contributes one marked submodel
elementarity axiom. Marking changes no old relation. -/
def Formula.elementarityAxiom {n : ℕ} (p : Formula n) : Formula 0 :=
  ((Formula.markAll n).gImp (p.rebase.gIff p.markRelativize)).universalClosure

theorem Formula.realize_elementarityAxiom {D : Type u} (R : RelationTape D) (S : Set D)
    {n : ℕ} (p : Formula n) :
    p.elementarityAxiom.realize (R.marked S) Fin.elim0 ↔
      ∀ t : Fin n → S, p.realize (R.restrict S) t ↔ p.realize R (Subtype.val ∘ t) := by
  rw [Formula.elementarityAxiom,Formula.realize_universalClosure]
  simp only [Formula.realize_gImp,Formula.realize_gIff,Formula.realize_markAll,Formula.realize_rebase]
  constructor
  · intro h t
    exact (Formula.realize_markRelativize R S p t).symm.trans
      ((h (Subtype.val ∘ t) (fun i => (t i).property)).symm)
  · intro h t ht
    let u : Fin n → S := fun i => ⟨t i,ht i⟩
    exact (h u).symm.trans (Formula.realize_markRelativize R S p u).symm

def properMarkAxiom : Formula 0 :=
  (Formula.existsOne (Formula.mark (0 : Fin 1))).gAnd
    (Formula.existsOne ((Formula.mark (0 : Fin 1)).neg))

theorem realize_properMarkAxiom {D : Type u} (R : RelationTape D) (S : Set D) :
    properMarkAxiom.realize (R.marked S) Fin.elim0 ↔ S.Nonempty ∧ S ≠ univ := by
  rw [properMarkAxiom,Formula.realize_gAnd]
  change (∃ a : D, (Formula.mark (0 : Fin 1)).realize (R.marked S) (Fin.snoc Fin.elim0 a)) ∧
      (∃ b : D, ¬ (Formula.mark (0 : Fin 1)).realize (R.marked S) (Fin.snoc Fin.elim0 b)) ↔ _
  have e (a : D) : (@Fin.snoc 0 (fun _ => D) Fin.elim0 a) (0 : Fin 1) = a := Fin.snoc_last _ _
  simp only [Formula.realize_mark,e]
  constructor
  · rintro ⟨ha,⟨x,hx⟩⟩
    exact ⟨ha,fun e => hx (e.symm ▸ mem_univ x)⟩
  · rintro ⟨ha,hN⟩
    exact ⟨ha,nonempty_compl.mpr hN⟩

/-- The elementary-pair theory is an actual set of infinitary sentences,
not an assumed constructor producing an uncountable model. -/
def fragmentPairTheory (P : SubformulaFragment) : Set (Formula 0) :=
  {properMarkAxiom} ∪ {ψ | ∃ (n : ℕ) (p : Formula n), p ∈ P.formulas n ∧ ψ=p.elementarityAxiom}

theorem fragmentPairTheory_exact {D : Type u} (P : SubformulaFragment) (R : RelationTape D) (S : Set D) :
    (∀ φ ∈ fragmentPairTheory P, φ.realize (R.marked S) Fin.elim0) ↔
      S.Nonempty ∧ S ≠ univ ∧ P.elementaryIn R S := by
  constructor
  · intro h
    obtain ⟨hS,hproper⟩ := (realize_properMarkAxiom R S).mp (h properMarkAxiom (Or.inl rfl))
    exact ⟨hS,hproper,fun n p hp =>
      (p.realize_elementarityAxiom R S).mp (h _ (Or.inr ⟨n,p,hp,rfl⟩))⟩
  · rintro ⟨hS,hproper,hElem⟩ φ (h|⟨n,p,hp,rfl⟩)
    · have he : φ = properMarkAxiom := h
      rw [he]
      exact (realize_properMarkAxiom R S).mpr ⟨hS,hproper⟩
    · exact (p.realize_elementarityAxiom R S).mpr (hElem n p hp)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_elementarityAxiom
#print axioms InvariantsUniversality.GregoryFragment.fragmentPairTheory_exact
