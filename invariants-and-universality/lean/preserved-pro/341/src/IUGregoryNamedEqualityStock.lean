import IUGregoryNamedCommitmentStock
import Mathlib.Data.Nat.Pairing

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- The complete finite equality diagram of the assigned old names.
Literal equality is grammar-level, hence this test is independent of
the relation tape and notices repeated old parameters. All unused cells
are the existing tautology; their values do not add any condition. -/
noncomputable def Formula.nameEqualityDiagram {D : Type u} {n : ℕ}
    (t : Fin n→D) : Formula n :=
  .conjunction fun c => if h : (Nat.unpair c).1<n ∧ (Nat.unpair c).2<n then
    let a : Fin n := ⟨(Nat.unpair c).1,h.1⟩
    let b : Fin n := ⟨(Nat.unpair c).2,h.2⟩
    if t a=t b then .equal a b else (Formula.equal a b).neg
  else (Formula.pureFalse n).neg

theorem Formula.realize_nameEqualityDiagram {D X : Type u} {n : ℕ}
    (t : Fin n→D) (I : RelationTape X) (s : Fin n→X) :
    (Formula.nameEqualityDiagram t).realize I s ↔ ∀ i j, s i=s j ↔ t i=t j := by
  constructor
  · intro h i j
    have q := h (Nat.pair i j)
    simp only [Nat.unpair_pair] at q
    rw [dite_eq_left (And.intro i.isLt j.isLt)] at q
    by_cases hEq : t i=t j
    · have hIJ : s i=s j := by simpa only [ite_eq_left hEq,Formula.realize] using q
      exact ⟨fun _=>hEq,fun _=>hIJ⟩
    · have hIJ : s i≠s j := by simpa only [ite_eq_right hEq,Formula.realize] using q
      exact ⟨fun h0=>(hIJ h0).elim,fun h0=>(hEq h0).elim⟩
  · intro h c
    by_cases q : (Nat.unpair c).1<n ∧ (Nat.unpair c).2<n
    · let i : Fin n := ⟨(Nat.unpair c).1,q.1⟩
      let j : Fin n := ⟨(Nat.unpair c).2,q.2⟩
      have e := h i j
      simp only [dite_eq_left q]
      change (if t i=t j then Formula.equal i j else (Formula.equal i j).neg).realize I s
      by_cases hEq : t i=t j
      · rw [ite_eq_left hEq]
        exact e.mpr hEq
      · rw [ite_eq_right hEq]
        exact fun z=>hEq (e.mp z)
    · have hTrue : ((Formula.pureFalse n).neg).realize I s :=
        (not_congr (Formula.realize_pureFalse I s)).mpr not_false
      simpa only [dite_eq_right q] using hTrue

namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}

/-- Every acceptable local move can be closed under the actual equality
diagram without changing the old base or creating a new consistency
assumption. The remaining two hypotheses are grammar-closure facts
for the independently represented admissible code. -/
def closeEquality {n : ℕ} (Γ : Set (Formula n)) (t : Fin n→D)
    (hAccept : AcceptableCommitment P red R Γ t)
    (hLegal : Legal n (insert (Formula.nameEqualityDiagram t) Γ))
    (hImp : ∀ q∈P.formulas n, (Formula.nameEqualityDiagram t).gImp q ∈ P.formulas n) :
    NamedCommitment P red R Legal where
  width := n
  names := t
  theory := insert (Formula.nameEqualityDiagram t) Γ
  legal := hLegal
  acceptable := acceptable_commits_true_base_test P red R Γ t _ _
    ((Formula.realize_nameEqualityDiagram t R t).mpr (fun _ _=>Iff.rfl))
    hAccept hImp (fun X I s=>
      (Formula.realize_nameEqualityDiagram t I s).trans
        (Formula.realize_nameEqualityDiagram t (red X I) s).symm)
  exactNames := fun _ I s h =>
    (Formula.realize_nameEqualityDiagram t I s).mp (h _ (Or.inl rfl))

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.Formula.realize_nameEqualityDiagram
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.closeEquality
