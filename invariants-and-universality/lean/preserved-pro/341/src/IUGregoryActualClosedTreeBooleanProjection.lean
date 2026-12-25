import IUGregoryActualBooleanClosedSectionNodeRead
import IUGregoryActualBooleanTreeBranchName
import IUGregoryActualNamedClosedBankCode

namespace InvariantsUniversality.GregoryFragment.BooleanTreeRank
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.OpenJoining1042.GuardedTrees InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

theorem actual_even_joined_witness_read (R : BooleanRead B) (V : ℕ→ℕ→B)
    (W : NamedClosedWitness.DigitPartition B) :
    evenRead (booleanReadEnumeration R (NamedClosedWitness.joinedWitnessName V W)) =
      booleanReadEnumeration R V := by
  funext i k
  change decide (NamedClosedWitness.joinedWitnessName V W (2*i) k∈R.yes) =
    decide (V i k∈R.yes)
  rw [NamedClosedWitness.joinedWitnessName_even]

theorem actual_odd_joined_witness_digit (R : BooleanRead B) (V : ℕ→ℕ→B)
    (W : NamedClosedWitness.DigitPartition B) (i k : ℕ) :
    oddRead (booleanReadEnumeration R (NamedClosedWitness.joinedWitnessName V W)) i k=true ↔
      W.digit i k∈R.yes := by
  change decide (NamedClosedWitness.joinedWitnessName V W (2*i+1) k∈R.yes)=true ↔ _
  rw [NamedClosedWitness.joinedWitnessName_odd,decide_eq_true_eq]

/-- The named last-digit partitions below the greatest fixed point
evaluate to an actual branch of the very same closed-section tree. -/
theorem actual_closedTree_support_le_named_projection (V : ℕ→ℕ→B)
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e) :
    ∃ W : NamedClosedWitness.DigitPartition B,
      treeSurvivor (literalNodeValue V F) [] ≤
        enumerationBooleanValue (NamedClosedWitness.joinedWitnessName V W)
          (NamedClosedWitness.bankCode e F) := by
  let L := literalNodeValue V F
  let p := treeSurvivor L []
  let W := actualBranchDigitPartition L p le_rfl
  let M (n : ℕ) : Set B := insert pᶜ (range (wordMass L p n))
  let D := range M ∪ literalNodeCovers V F
  have topM (n : ℕ) : sSup (M n) = ⊤ := by
    change sSup (insert pᶜ (range (wordMass L p n))) = ⊤
    rw [sSup_insert,sSup_range,wordMass_total L p le_rfl]
    exact compl_sup_eq_top
  refine ⟨W,actual_enumeration_le_of_reads _ _ p D
    ((countable_range M).union (literalNodeCovers_countable V F)) ?_ ?_⟩
  · rintro C (⟨n,rfl⟩ | h)
    · exact topM n
    · exact literalNodeCovers_top V F C h
  · intro R covers liveRoot
    let z := booleanReadEnumeration R (NamedClosedWitness.joinedWitnessName V W)
    let w := NamedClosedWitness.decodeJoinedWitness (oddRead z)
    have rC : R.respects (literalNodeCovers V F) := fun C h=>covers C (Or.inr h)
    have branch : Branch (literalOriginalSectionTree F (evenRead z)) w := by
      intro n
      obtain ⟨_,which,hr⟩ := covers (M n) (Or.inl ⟨n,rfl⟩)
      rcases Set.mem_insert_iff.mp which with he | ⟨t,rfl⟩
      · exact (R.not_compl liveRoot (he ▸ hr)).elim
      · have node : L (List.ofFn t)∈R.yes :=
          R.up hr ((wordMass_le_survivor L p le_rfl n t).trans
            ((treeSurvivor_eq L (List.ofFn t)).le.trans inf_le_left))
        have same (i : Fin n) : w i.val=t i := by
          have chosen : W.digit i.val (t i)∈R.yes :=
            R.up hr (wordMass_le_actual_branch_digit L p le_rfl n t i)
          have mark : oddRead z i.val (t i)=true := (actual_odd_joined_witness_digit R V W _ _).mpr chosen
          have unique (j : ℕ) (hj : oddRead z i.val j=true) : j=t i := by
            by_contra ne
            have d := disjoint_iff.mp (W.unique i.val j (t i) ne)
            exact R.zero (d ▸ R.meet ((actual_odd_joined_witness_digit R V W _ _).mp hj) chosen)
          exact NamedClosedWitness.decodeJoinedWitness_exact (oddRead z) i.val (t i) mark unique
        have exactWord : finitePrefix w n = List.ofFn t := congrArg List.ofFn (funext same)
        rw [exactWord,actual_even_joined_witness_read R V W]
        exact (literalNodeValue_read V F R rC _).mp node
    exact (NamedClosedWitness.bankCode_eval e onto F z).mpr
      ((literalOriginalSectionTree_branch_iff F (evenRead z) w).mp branch)

/-- A named branch cannot leave the actual greatest fixed point:
any allegedly positive gap would yield one countable reader taking
the exact rank covers and evaluating a contradictory strict descent. -/
theorem actual_named_projection_le_closedTree_support (V : ℕ→ℕ→B)
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (W : NamedClosedWitness.DigitPartition B) :
    enumerationBooleanValue (NamedClosedWitness.joinedWitnessName V W)
      (NamedClosedWitness.bankCode e F) ≤ treeSurvivor (literalNodeValue V F) [] := by
  let U := NamedClosedWitness.joinedWitnessName V W
  let c := NamedClosedWitness.bankCode e F
  let L := literalNodeValue V F
  let p := enumerationBooleanValue U c ⊓ (treeSurvivor L [])ᶜ
  by_contra no
  have nonzero : p ≠ ⊥ := by
    intro h
    exact no (disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr h.le))
  let M := literalNodeCovers V F ∪ treeRankCovers L
  let D := M ∪ enumerationBooleanCovers U c
  have count : D.Countable :=
    ((literalNodeCovers_countable V F).union (treeRankCovers_countable L)).union
      (enumerationBooleanCovers_countable U c)
  have top : ∀ C∈D,sSup C=⊤ := by
    rintro C ((h | h) | h)
    · exact literalNodeCovers_top V F C h
    · exact treeRankCovers_top L C h
    · exact enumerationBooleanCovers_top U c h
  obtain ⟨R,hP,rs⟩ := exists_booleanRead_respecting count top nonzero
  let z := booleanReadEnumeration R U
  let w := NamedClosedWitness.decodeJoinedWitness (oddRead z)
  have value : c.eval z := (enumerationBoolean_read U c R (fun C h=>rs C (Or.inr h))).mp
    (R.up hP inf_le_left)
  have good := (NamedClosedWitness.bankCode_eval e onto F z).mp value
  have branch := (literalOriginalSectionTree_branch_iff F (evenRead z) w).mpr good
  have hL : ∀ n,L (finitePrefix w n)∈R.yes := by
    intro n
    apply (literalNodeValue_read V F R (fun C h=>rs C (Or.inl (Or.inl h))) _).mpr
    simpa only [z,U,actual_even_joined_witness_read] using branch n
  exact actual_rank_read_no_branch L (literalNodeValue_down V F) R
    (fun C h=>rs C (Or.inl (Or.inr h))) (R.up hP inf_le_right)
    (finitePrefix w) w (prefix_succ w) hL

theorem actual_closedTree_support_eq_all_named_projections (V : ℕ→ℕ→B)
    (F : Set ForbiddenCylinder) (e : ℕ→ForbiddenCylinder) (onto : Surjective e) :
    treeSurvivor (literalNodeValue V F) [] =
      ⨆ W : NamedClosedWitness.DigitPartition B,
        enumerationBooleanValue (NamedClosedWitness.joinedWitnessName V W) (NamedClosedWitness.bankCode e F) := by
  apply le_antisymm
  · obtain ⟨W,h⟩ := actual_closedTree_support_le_named_projection V F e onto
    exact h.trans (le_iSup (fun W' => enumerationBooleanValue
      (NamedClosedWitness.joinedWitnessName V W') (NamedClosedWitness.bankCode e F)) W)
  · exact iSup_le (actual_named_projection_le_closedTree_support V F e onto)

end InvariantsUniversality.GregoryFragment.BooleanTreeRank

#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.actual_closedTree_support_eq_all_named_projections
