import DouchaSweepGoodGraph16410

/-! An indexed edge records the legal action chosen by the actual
ranked schedule, with the literal old/new value tables. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 44000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawSweepAction (M : ZFCModel.{0})
    (N lo hi baseMul baseInv plan roster rights key out : M.obj) : Prop :=
  ∃ i state l r p q old l' r' p' q' new rank node cut a inv,
    key = M.ordered i state ∧ RawPackState M state l r p q old ∧ RawPackState M out l' r' p' q' new ∧
    M.atPair plan i rank ∧ M.atPair roster rank node ∧
    ((M.mem rank rights ∧ M.atPair hi node cut ∧ M.atPair old node a) ∨
      (¬M.mem rank rights ∧ M.atPair lo node cut ∧ ∃ v, M.atPair old node v ∧ M.atPair baseInv v a)) ∧
    M.atPair baseInv a inv ∧ RawSweepValueMove M N lo hi baseMul cut a inv old new

theorem dRawSweepAction (M : ZFCModel.{0}) (N lo hi baseMul baseInv plan roster rights key out : Nat) :
    M.D (fun e => RawSweepAction M (e N) (e lo) (e hi) (e baseMul) (e baseInv) (e plan) (e roster)
      (e rights) (e key) (e out)) := by
  unfold RawSweepAction
  iterate 17 apply D.some
  refine (D.orderedEq M (key+17) 16 15).both ((dRawPackState M 15 14 13 12 11 10).both
    ((dRawPackState M (out+17) 9 8 7 6 5).both ((D.atPair M (plan+17) 16 4).both
    ((D.atPair M (roster+17) 4 3).both ?_))))
  exact (((D.atom M 4 (rights+17)).both ((D.atPair M (hi+17) 3 2).both (D.atPair M 10 3 1))).either
    ((D.atom M 4 (rights+17)).neg.both ((D.atPair M (lo+17) 3 2).both
      (((D.atPair M 11 4 0).both (D.atPair M (baseInv+18) 0 2)).some)))).both
    ((D.atPair M (baseInv+17) 1 0).both (dRawSweepValueMove M (N+17) (lo+17) (hi+17) (baseMul+17) 2 1 0 10 5))

theorem sweep_action_graph (M : ZFCModel.{0})
    (N lo hi baseMul baseInv plan roster rights count Box : M.obj) :
    ∃ Keys Edge, M.Product count Box Keys ∧ M.Rel Keys Box Edge
      (RawSweepAction M N lo hi baseMul baseInv plan roster rights) := by
  obtain ⟨Keys,K⟩ := M.cartesian count Box
  let params := push N (push lo (push hi (push baseMul (push baseInv (push plan (push roster (M.env rights)))))))
  obtain ⟨E,HE⟩ := M.relate Keys Box params
    (fun e => RawSweepAction M (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 0) (e 1))
    (dRawSweepAction M 5 6 7 8 9 10 11 12 0 1)
  exact ⟨Keys,E,K,HE⟩

end IU16410.DouchaMixed

