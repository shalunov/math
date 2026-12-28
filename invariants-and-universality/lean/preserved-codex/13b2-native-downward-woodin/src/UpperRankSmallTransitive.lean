import UpperRankStrengthWitness

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H A T : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
include h v

/-- An internally small subset of the original rank segment is itself
an element of that segment. The bound comes from the real internal
identity graph on the subset, not from external cardinality. -/
theorem rank_mem_of_small_subset (s : Small M κ A) (sub : M.sub A (M.app H κ)) :
    M.mem A (M.app H κ) := by
  obtain ⟨_,r⟩ := M.relate A (M.app H κ) (M.env A) (fun t => t 0 = t 1) (by sets16410)
  change M.Rel A (M.app H κ) _ (fun x y => x = y) at r
  obtain ⟨f,fm,eq⟩ := select r (fun x hx => ⟨x,sub _ hx,rfl⟩)
  obtain ⟨I,ir,exactI⟩ := rank_map_image h v s fm
  have iA : I = A := M.laws.ext _ _ (fun x => by
    constructor
    · intro xi
      obtain ⟨y,ya,p⟩ := (exactI _).mp xi
      exact ((eq _ ya).trans (map_at fm p)) ▸ ya
    · intro xa
      exact (exactI _).mpr ⟨x,xa,(congrArg (M.atPair f x) (eq x xa)).mpr (fm.2 _ xa).2⟩)
  exact iA ▸ ir

/-- A transitive set with small internal cardinality automatically has
rank below the inaccessible bound. No external well-foundedness is used:
the set of genuinely bad members has a least member by model Foundation. -/
theorem rank_mem_of_small_transitive (sm : Small M κ T) (tr : M.isTrans T) :
    M.mem T (M.app H κ) := by
  classical
  obtain ⟨C,c⟩ := M.cut T (M.env (M.app H κ)) (fun t => ¬ M.mem (t 0) (t 1)) (by sets16410)
  change ∀ x, M.mem x C ↔ M.mem x T ∧ ¬ M.mem x (M.app H κ) at c
  have inside : M.sub T (M.app H κ) := by
    intro x hx
    apply Classical.byContradiction
    intro no
    obtain ⟨b,bc,min⟩ := M.laws.foundation C (nonempty_set ((c _).mpr ⟨hx,no⟩))
    obtain ⟨bt,br⟩ := (c _).mp bc
    have bsub : M.sub b T := tr _ bt
    have sb : Small M κ b := sm.mono (sub_bound bsub)
    apply br (rank_mem_of_small_subset h v sb ?_)
    intro a ab
    exact Classical.byContradiction (fun an => min a ab ((c _).mpr ⟨bsub _ ab,an⟩))
  exact rank_mem_of_small_subset h v sm inside

/-- In particular the exact range of a represented collapse is in the
rank segment once the source is small and the range is transitive. -/
theorem rank_mem_of_small_transitive_onto {f : M.obj}
    (sm : Small M κ A) (fm : M.Map f A T) (onto : M.Onto f A T) (tr : M.isTrans T) :
    M.mem T (M.app H κ) := by
  obtain ⟨_,r⟩ := M.relate T A (M.env f) (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
  change M.Rel T A _ (fun t a => M.atPair f a t) at r
  have bd : M.AtMost T A := disjoint_codes r (fun t ht => by
    obtain ⟨a,ha,eq⟩ := onto _ ht
    exact ⟨a,ha,eq ▸ (fm.2 _ ha).2⟩) (fun _ _ _ _ _ _ p q =>
    (map_at fm p).symm.trans (map_at fm q))
  exact rank_mem_of_small_transitive h v (sm.mono bd) tr

end IU13B2.Dyadic.InternalTree.Loom.RankSets
