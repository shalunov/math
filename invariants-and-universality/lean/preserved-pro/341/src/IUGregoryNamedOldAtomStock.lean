import IUGregoryNamedServeStock

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P finitePairBaseReduct R Legal

/-- Add the actual old bit of the indicated relation tape, not an
independently chosen Boolean code. Both signs preserve acceptability
because their readings are the old base reduct on every provisional
carrier. -/
theorem serve_old_atom_at (A : State) (k l : ℕ) (j : Fin k→Fin A.width)
    (hYes : ∀ q∈P.formulas A.width, (Formula.relation l j).gImp q ∈ P.formulas A.width)
    (hNo : ∀ q∈P.formulas A.width, (Formula.relation l j).neg.gImp q ∈ P.formulas A.width)
    (posLegal : Legal A.width (insert ((Formula.relation (n:=k) (k:=k) (l+5) id).renameSlots j) A.theory))
    (negLegal : Legal A.width (insert ((Formula.relation (n:=k) (k:=k) (l+5) id).neg.renameSlots j) A.theory)) :
    ∃ B : State, B.Refines A ∧ B.OldAtomSolved k l (A.names∘j) := by
  let old : Formula A.width := Formula.relation l j
  let atom : Formula k := Formula.relation (k:=k) (l+5) id
  have read (X : Type u) (I : RelationTape X) (s : Fin A.width→X) :
      (atom.renameSlots j).realize I s ↔ old.realize (finitePairBaseReduct X I) s := Iff.rfl
  by_cases ht : R k l (A.names∘j)
  · have h := acceptable_commits_true_base_test P finitePairBaseReduct R A.theory A.names
      old (atom.renameSlots j) ht A.acceptable hYes read
    obtain ⟨B,hB,hp⟩ := A.commit_one_at j atom h posLegal
    exact ⟨B,hB,fun _=>hp,fun hf=>(hf ht).elim⟩
  · have h := acceptable_commits_true_base_test P finitePairBaseReduct R A.theory A.names
      old.neg (atom.neg.renameSlots j) ht A.acceptable hNo
      (fun X I s=>not_congr (read X I s))
    obtain ⟨B,hB,hp⟩ := A.commit_one_at j atom.neg h negLegal
    exact ⟨B,hB,fun ht'=>(ht ht').elim,fun _=>hp⟩

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.serve_old_atom_at
