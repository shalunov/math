import DouchaExecuteOneDepth16410

/-! The depth roster is a genuine finite subset of the internal node
ordinal. Its visitation order is the reverse of the actual depths. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 41000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private def RawNodeDepthBound (M : ZFCModel.{0}) (N depth i : M.obj) : Prop :=
  ∀ d, M.mem i N → M.atPair depth i d → (d = i ∨ M.mem d i)

private theorem dRawNodeDepthBound (M : ZFCModel.{0}) (N depth i : Nat) :
    M.D (fun s => RawNodeDepthBound M (s N) (s depth) (s i)) := by
  unfold RawNodeDepthBound
  repeat first | apply D.atPair | apply D.atom | apply D.equal | apply D.every |
    apply D.imp | apply D.either

/-- The actual depth never exceeds the actual node index. This uses
model Foundation/induction and the checked parent-smaller equations. -/
theorem node_depth_bounded {N space parent depth paths t : M.obj}
    (T : InternalParentCode M N space parent depth paths) (tn : M.mem t N) :
    CutLE M (M.app depth t) t := by
  have all : ∀ i, M.mem i M.omega → RawNodeDepthBound M N depth i := by
    refine model_omega_strong M (push N (M.env depth))
      (fun s => RawNodeDepthBound M (s 1) (s 2) (s 0)) (dRawNodeDepthBound M 1 2 0) ?_
    intro i iw past d hi hit
    have eq := map_at T.depthMap hit
    by_cases z : i = M.empty
    · exact .inl (eq.symm.trans ((congrArg (M.app depth) z).trans (T.depthRoot.trans z.symm)))
    · let u := M.app parent i
      have ui := T.parentSmaller i hi z
      have uN := (T.parentMap.2 _ hi).1
      have up := past u ui _ uN (T.depthMap.2 _ uN).2
      have predLt : M.mem (M.app depth u) i :=
        up.elim (fun e => e.symm ▸ ui) (fun h => M.omega_ord.2.1 _ iw _ ui _ h)
      have swap := eq.symm.trans (T.depthStep _ hi z)
      exact swap.symm ▸ collapse_succ_le iw predLt
  exact all t (M.omega_ord.1 _ T.nodeCount _ tn) _ tn (T.depthMap.2 _ tn).2

theorem zero_depth_is_root {N space parent depth paths t : M.obj}
    (T : InternalParentCode M N space parent depth paths)
    (tn : M.mem t N) (d0 : M.app depth t = M.empty) : t = M.empty := by
  apply Classical.byContradiction
  intro h
  exact M.succ_ne _ ((T.depthStep _ tn h).symm.trans d0)

structure DescendingDepths (M : ZFCModel.{0}) (N depth levels count order : M.obj) : Prop where
  exactSet : ∀ k, M.mem k levels ↔ k ≠ M.empty ∧ ∃ t, M.mem t N ∧ M.app depth t = k
  inside : M.sub levels N
  map : ActionRoster M levels M.empty count order
  descending : ∀ i j, M.mem i count → M.mem j count →
    (M.mem i j ↔ M.mem (M.app order j) (M.app order i))

/-- Enumerate exactly the depths which occur, excluding the root's
already normalized zero depth. -/
theorem descending_depth_roster {N space parent depth paths : M.obj}
    (T : InternalParentCode M N space parent depth paths) :
    ∃ levels count order, DescendingDepths M N depth levels count order := by
  obtain ⟨K,H⟩ := M.cut N (push M.empty (push depth (M.env N)))
    (fun e => e 0 ≠ e 1 ∧ ∃ t, M.mem t (e 3) ∧ M.atPair (e 2) t (e 0))
    ((D.equal M 0 1).neg.both (((D.atom M 0 4).both (D.atPair M 3 0 1)).some))
  change ∀ k, M.mem k K ↔ M.mem k N ∧ k ≠ M.empty ∧ ∃ t, M.mem t N ∧ M.atPair depth t k at H
  have sub : M.sub K N := fun k hk => ((H k).mp hk).1
  have read (k : M.obj) : M.mem k K ↔ k ≠ M.empty ∧ ∃ t, M.mem t N ∧ M.app depth t = k := by
    constructor
    · rintro kh
      obtain ⟨_,nz,t,tn,tk⟩ := (H k).mp kh
      exact ⟨nz,t,tn,map_at T.depthMap tk⟩
    · rintro ⟨nz,t,tn,eq⟩
      have bound := node_depth_bounded T tn
      have kN := bound.elim (fun e => (e.symm.trans eq) ▸ tn)
        (fun h => eq ▸ M.omega_ord.2.1 _ T.nodeCount _ tn _ h)
      exact (H k).mpr ⟨kN,nz,t,tn,eq ▸ (T.depthMap.2 _ tn).2⟩
  obtain ⟨count,order,A⟩ := sorted_action_roster (rights := M.empty) T.nodeCount sub
  refine ⟨K,count,order,read,sub,A,?_⟩
  intro i j ii jj
  exact (A.order _ _ ii jj).trans
    ⟨fun h => h.elim (fun bad => (M.laws.empty_spec _ bad.1).elim) (fun p => p.2.2),
      fun h => .inr ⟨M.laws.empty_spec _,M.laws.empty_spec _,h⟩⟩

end IU16410.DouchaMixed

