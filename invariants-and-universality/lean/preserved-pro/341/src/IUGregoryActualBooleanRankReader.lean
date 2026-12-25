import IUGregoryActualBooleanTreeRankLoss
import IUGregoryActualBooleanReadCore
import Mathlib.Data.List.Induction
import Mathlib.Order.WellFounded

namespace InvariantsUniversality.GregoryFragment.BooleanTreeRank
open Set Function Order Ordinal
open InvariantsUniversality.HomogeneousHost
open scoped Classical
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

theorem treeSurvivor_prefix (live : List ℕ→B)
    (down : ∀ t i,live (t++[i]) ≤ live t) (t : List ℕ) :
    treeSurvivor live t ≤ treeSurvivor live [] := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t i ih =>
    have one : treeSurvivor live (t++[i]) ≤ treeSurvivor live t := by
      rw [treeSurvivor_eq live t]
      refine le_inf ?_ (le_iSup (fun j => treeSurvivor live (t++[j])) i)
      exact (treeSurvivor_eq live (t++[i])).le.trans (inf_le_left.trans (down t i))
    exact one.trans ih

noncomputable def treeRankCover (live : List ℕ→B) (t : List ℕ) : Set B :=
  insert (treeSurvivor live t) (range (fun a : Iio (rankBoundary B) => treeRankLoss live t a.val))

noncomputable def treeRankCovers (live : List ℕ→B) : Set (Set B) :=
  range (treeRankCover live)

theorem treeRankCovers_countable (live : List ℕ→B) : (treeRankCovers live).Countable :=
  countable_range _

theorem treeRankCovers_top (live : List ℕ→B) :
    ∀ c∈treeRankCovers live,sSup c=⊤ := by
  rintro _ ⟨t,rfl⟩
  rw [treeRankCover,sSup_insert,sSup_range,treeRankLoss_iSup,treeStage_boundary,sup_compl_eq_top]

/-- A countable bank of exact ordinal covers is sufficient. The cover
at a single node can have arbitrarily many pieces; no unjustified
countability of the rank or of the old carrier is imposed. -/
theorem actual_rank_read_no_branch (live : List ℕ→B)
    (down : ∀ t i,live (t++[i])≤live t) (R : BooleanRead B)
    (respect : R.respects (treeRankCovers live))
    (negative : (treeSurvivor live [])ᶜ∈R.yes)
    (s : ℕ→List ℕ) (w : ℕ→ℕ)
    (snoc : ∀ n,s (n+1)=s n++[w n]) (branch : ∀ n,live (s n)∈R.yes) : False := by
  have ranks (n : ℕ) :
      ∃ a : Iio (rankBoundary B),treeRankLoss live (s n) a.val∈R.yes := by
    obtain ⟨_,hC,hy⟩ := respect (treeRankCover live (s n)) ⟨s n,rfl⟩
    rcases Set.mem_insert_iff.mp hC with e | ⟨a,rfl⟩
    · have root : treeSurvivor live []∈R.yes :=
        R.up (e ▸ hy) (treeSurvivor_prefix live down (s n))
      exact (R.not_compl root negative).elim
    · exact ⟨a,hy⟩
  choose rank selected using ranks
  have downRank (n : ℕ) : (rank (n+1)).val < (rank n).val := by
    by_contra! no
    have hChild := selected (n+1)
    rw [snoc n] at hChild
    have both := R.meet (R.meet (branch n) hChild) (selected n)
    exact R.zero (treeRankLoss_child_incompatible live (s n) (w n)
      (rank n).val (rank (n+1)).val no ▸ both)
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨fun n => (rank n).val,rfl,downRank⟩) (wellFounded_lt.apply (rank 0).val)

end InvariantsUniversality.GregoryFragment.BooleanTreeRank

#print axioms InvariantsUniversality.GregoryFragment.BooleanTreeRank.actual_rank_read_no_branch
