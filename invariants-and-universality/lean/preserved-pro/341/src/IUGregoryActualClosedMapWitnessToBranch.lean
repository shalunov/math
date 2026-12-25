import IUGregoryActualNamedWitnessCoordinatePull
import IUGregoryActualRootMapLiteralSelector
import Mathlib.Data.List.Basic

namespace InvariantsUniversality.GregoryFragment
open Set Function
open InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

def mapBranchSlot (z : Baire) (i : ℕ) : ℕ := Encodable.encode (finitePrefix z (i+1))

def mapBranchAtDigit (_ : ℕ) (m : ℕ) : ℕ :=
  ((Encodable.decode (α:=Address) m).getD []).getLast?.getD 0

/-- Along an actual source branch, the last digit of the target image
of its next node is the next digit of an actual target branch. -/
theorem rootMap_branch_pull {S T : RootedTree} {z w : Baire}
    (hz : Branch S z) (h : RootMap S T (decodeMap w)) :
    Branch T (fun i=>mapBranchAtDigit i (w (mapBranchSlot z i))) := by
  let y : Baire := fun i=>mapBranchAtDigit i (w (mapBranchSlot z i))
  have step (n : ℕ) : TreeStep T.carrier
      (decodeMap w (finitePrefix z (n+1))) (decodeMap w (finitePrefix z n)) :=
    h.2 _ _ ⟨z n,prefix_succ z n,hz (n+1)⟩
  have read (n : ℕ) : finitePrefix y n=decodeMap w (finitePrefix z n) := by
    induction n with
    | zero =>
      change []=decodeMap w []
      exact h.1.symm
    | succ n ih =>
      obtain ⟨i,e,_⟩ := step n
      have digit : y n=i := by
        change (decodeMap w (finitePrefix z (n+1))).getLast?.getD 0=i
        rw [e]
        simp
      rw [prefix_succ,ih,digit,e]
  intro n
  rw [read]
  cases n with
  | zero =>
    change decodeMap w []∈T.carrier
    exact h.1.symm ▸ T.root
  | succ n =>
    obtain ⟨_,_,live⟩ := step n
    exact live

/-- An actual Boolean root map witness is carried to an actual Boolean
branch name. This uses the same ground real reader and the same
specified original code; its truth is checked against only actual
countable cover tests. -/
theorem joined_witness_root_map_forces_original_branch
    (V : ℕ→ℕ→B) (W : DigitPartition B)
    (S : RootedTree) (z : Baire) (hz : Branch S z) (T : ValueList→RootedTree)
    (mapCode branchCode : EnumerationTest)
    (readMap : ∀ q,mapCode.eval q↔RootMap S (T (evenRead q))
      (decodeMap (decodeJoinedWitness (oddRead q))))
    (readBranch : ∀ q,branchCode.eval q↔Branch (T (evenRead q)) (decodeJoinedWitness (oddRead q)))
    (one : enumerationBooleanValue (joinedWitnessName V W) mapCode=⊤) :
    enumerationBooleanValue (joinedWitnessName V (coordinateWitnessPull W (mapBranchSlot z) mapBranchAtDigit))
      branchCode=⊤ := by
  let W' := coordinateWitnessPull W (mapBranchSlot z) mapBranchAtDigit
  let A := enumerationBooleanCovers (joinedWitnessName V W) mapCode
  let D := A ∪ digitRowCovers W
  have ct : D.Countable := (enumerationBooleanCovers_countable _ _).union
    (digitRowCovers_countable W)
  have covers : ∀ U∈D,sSup U=⊤ := by
    intro U hU
    rcases hU with hm|hd
    · exact enumerationBooleanCovers_top _ _ hm
    · exact digitRowCovers_top W U hd
  apply enumerationBooleanValue_top_of_reads (joinedWitnessName V W') branchCode D ct covers
  intro R meets
  let x := booleanReadEnumeration R (joinedWitnessName V W)
  let y := booleanReadEnumeration R (joinedWitnessName V W')
  have mapTruth : mapCode.eval x := by
    apply (enumerationBoolean_read (joinedWitnessName V W) mapCode R
      (fun U hU=>meets U (Or.inl hU))).mp
    rw [one]
    exact R.one
  have even : evenRead y=evenRead x :=
    (joinedWitness_even_read V W' R).trans (joinedWitness_even_read V W R).symm
  have digits : decodeJoinedWitness (oddRead y)=
      fun i=>mapBranchAtDigit i ((decodeJoinedWitness (oddRead x)) (mapBranchSlot z i)) :=
    funext fun i=>joinedWitness_odd_read_coordinatePull V W R
      (fun U hU=>meets U (Or.inr hU)) (mapBranchSlot z) mapBranchAtDigit i
  apply (readBranch y).mpr
  rw [even,digits]
  exact rootMap_branch_pull hz ((readMap x).mp mapTruth)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.joined_witness_root_map_forces_original_branch
