import IUGregoryActualClosedTreeBooleanProjection
import IUGregoryActualPrintedInjectiveNecessity

namespace InvariantsUniversality.GregoryFragment.BooleanTreeRank
open Set Function
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.OpenJoining1042.GuardedTrees InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Exact analytic inclusion is preserved for an original Boolean
name known to enumerate injectively. If the comparison failed, the
same countable read would evaluate an actual positive first-bank
witness and a well-founded ordinal ranking of the second bank. -/
theorem actual_closedTree_inclusion_on_named_injective (V : ℕ→ℕ→B)
    (F G : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (incl : ∀ q : ValueList,Injective q →
      (∃ w,AvoidsForbidden F q w) → ∃ w,AvoidsForbidden G q w)
    (test : EnumerationTest) (exactTest : ∀ q : ValueList,test.eval q↔Injective q)
    (topTest : enumerationBooleanValue V test=⊤) :
    treeSurvivor (literalNodeValue V F) [] ≤ treeSurvivor (literalNodeValue V G) [] := by
  let P := treeSurvivor (literalNodeValue V F) []
  let L := literalNodeValue V G
  let b := P ⊓ (treeSurvivor L [])ᶜ
  by_contra no
  have nonzero : b≠⊥ := by
    intro eq
    exact no (disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr eq.le))
  obtain ⟨W,support⟩ := actual_closedTree_support_le_named_projection V F e onto
  let U := NamedClosedWitness.joinedWitnessName V W
  let c := NamedClosedWitness.bankCode e F
  let D := (literalNodeCovers V G ∪ treeRankCovers L) ∪
    (enumerationBooleanCovers U c ∪ enumerationBooleanCovers V test)
  have cD : D.Countable :=
    ((literalNodeCovers_countable V G).union (treeRankCovers_countable L)).union
      ((enumerationBooleanCovers_countable U c).union (enumerationBooleanCovers_countable V test))
  have tD : ∀ C∈D,sSup C=⊤ := by
    rintro C ((h | h) | (h | h))
    · exact literalNodeCovers_top V G C h
    · exact treeRankCovers_top L C h
    · exact enumerationBooleanCovers_top U c h
    · exact enumerationBooleanCovers_top V test h
  obtain ⟨R,hit,rs⟩ := exists_booleanRead_respecting cD tD nonzero
  let q := booleanReadEnumeration R V
  let z := booleanReadEnumeration R U
  let w := NamedClosedWitness.decodeJoinedWitness (oddRead z)
  have iq : Injective q := (exactTest q).mp
    ((enumerationBoolean_read V test R (fun C h=>rs C (Or.inr (Or.inr h)))).mp (topTest.symm ▸ R.one))
  have s : c.eval z := (enumerationBoolean_read U c R (fun C h=>rs C (Or.inr (Or.inl h)))).mp
    (R.up hit (inf_le_left.trans support))
  have f : AvoidsForbidden F q w := by
    have h := (NamedClosedWitness.bankCode_eval e onto F z).mp s
    simpa only [z,U,actual_even_joined_witness_read] using h
  obtain ⟨v,g⟩ := incl q iq ⟨w,f⟩
  have branch := (literalOriginalSectionTree_branch_iff G q v).mpr g
  have live : ∀ n,L (finitePrefix v n)∈R.yes := by
    intro n
    exact (literalNodeValue_read V G R (fun C h=>rs C (Or.inl (Or.inl h))) _).mpr
      (branch n)
  exact actual_rank_read_no_branch L (literalNodeValue_down V G) R
    (fun C h=>rs C (Or.inl (Or.inr h))) (R.up hit inf_le_right)
    (finitePrefix v) v (prefix_succ v) live

theorem actual_analytic_banks_same_named_projection_on_injective
    (V : ℕ→ℕ→B) (F G : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (same : ∀ q : ValueList,Injective q →
      ((∃ w,AvoidsForbidden F q w)↔∃ w,AvoidsForbidden G q w))
    (test : EnumerationTest) (exactTest : ∀ q : ValueList,test.eval q↔Injective q)
    (topTest : enumerationBooleanValue V test=⊤) :
    (⨆ W : NamedClosedWitness.DigitPartition B,
      enumerationBooleanValue (NamedClosedWitness.joinedWitnessName V W)
        (NamedClosedWitness.bankCode e F)) =
    (⨆ W : NamedClosedWitness.DigitPartition B,
      enumerationBooleanValue (NamedClosedWitness.joinedWitnessName V W)
        (NamedClosedWitness.bankCode e G)) := by
  rw [← actual_closedTree_support_eq_all_named_projections V F e onto,
    ← actual_closedTree_support_eq_all_named_projections V G e onto]
  exact le_antisymm
    (actual_closedTree_inclusion_on_named_injective V F G e onto
      (fun q h => (same q h).mp) test exactTest topTest)
    (actual_closedTree_inclusion_on_named_injective V G F e onto
      (fun q h => (same q h).mpr) test exactTest topTest)

end InvariantsUniversality.GregoryFragment.BooleanTreeRank

#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.actual_analytic_banks_same_named_projection_on_injective
