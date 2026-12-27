import DouchaLeftNodeTransfer16410

/-! Read an actual ancestor at a prescribed internal depth. The
minimum is taken inside the model-coded parent path. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private def RawDepthCut (M : ZFCModel.{0}) (path depth target i : M.obj) : Prop :=
  ∃ t d, M.atPair path i t ∧ M.atPair depth t d ∧ (d = target ∨ M.mem d target)

private theorem dRawDepthCut (M : ZFCModel.{0}) (path depth target i : Nat) :
    M.D (fun s => RawDepthCut M (s path) (s depth) (s target) (s i)) := by
  unfold RawDepthCut
  repeat first | apply D.atPair | apply D.equal | apply D.atom |
    apply D.some | apply D.both | apply D.either

/-- On each literal model-finite parent path, every smaller internal
depth is attained by an actual proper ancestor of the original node. -/
theorem ancestor_at_depth {N space parent depth paths t k : M.obj}
    (T : InternalParentCode M N space parent depth paths)
    (tn : M.mem t N) (klt : M.mem k (M.app depth t)) :
    ∃ u, M.mem u N ∧ ProperAncestor M depth paths t u ∧ M.app depth u = k := by
  classical
  let d := M.app depth t
  let path := M.app paths t
  have R := T.runs t tn
  have kω := M.omega_ord.1 _ R.length _ klt
  have zeroLe : M.empty = k ∨ M.mem M.empty k := by
    rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 kω with eq|h|h
    · exact .inl eq
    · exact .inr h
    · exact (M.laws.empty_spec _ h).elim
  have atD : M.mem d (M.succ d) := (M.mem_succ _ _).mpr (.inr rfl)
  have rootRead : M.app depth (M.app path d) = M.empty := by rw [R.stop,T.depthRoot]
  obtain ⟨C,H⟩ := M.cut (M.succ d) (push path (push depth (M.env k)))
    (fun s => RawDepthCut M (s 1) (s 2) (s 3) (s 0)) (dRawDepthCut M 1 2 3 0)
  have read (i : M.obj) (ip : M.mem i (M.succ d)) :
      M.mem i C ↔ M.app depth (M.app path i) = k ∨ M.mem (M.app depth (M.app path i)) k := by
    refine ((H i).trans ⟨?_,?_⟩)
    · rintro ⟨_,u,e,rp,rd,hit⟩
      change e = k ∨ M.mem e k at hit
      change M.atPair path i u at rp
      change M.atPair depth u e at rd
      rwa [map_at R.map rp,map_at T.depthMap rd]
    · intro hit
      exact ⟨ip,_,_,(R.map.2 _ ip).2,(T.depthMap.2 _ (R.map.2 _ ip).1).2,hit⟩
  have root : M.mem d C := (read d atD).mpr (rootRead.symm ▸ zeroLe)
  obtain ⟨j,jC,least⟩ := M.laws.foundation C (nonempty_set root)
  have jTop := ((H j).mp jC).1
  have jw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ R.length) _ jTop
  have noZero : j ≠ M.empty := by
    intro eq
    have hit := (read j jTop).mp jC
    rw [eq,R.start] at hit
    exact hit.elim (fun h => not_self M _ (h.symm ▸ klt))
      (fun h => not_self M _ (M.omega_ord.2.1 _ R.length _ klt _ h))
  obtain ⟨s,sw,js⟩ := (M.pred j jw).resolve_left noZero
  have sd := insertion_predecessor_row R.length (js ▸ jTop)
  have sp := (M.mem_succ _ _).mpr (.inl sd)
  have sj : M.mem s j := js.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
  have sn := (R.map.2 _ sp).1
  have oldHigh : ¬(M.app depth (M.app path s) = k ∨ M.mem (M.app depth (M.app path s)) k) :=
    fun h => least s sj ((read s sp).mpr h)
  have noRoot : M.app path s ≠ M.empty := by
    intro eq
    apply oldHigh
    rw [eq,T.depthRoot]
    exact zeroLe
  have step : M.app depth (M.app path s) = M.succ (M.app depth (M.app path j)) := by
    have rw' : M.app path j = M.app parent (M.app path s) := js.symm ▸ R.step s sd
    exact (T.depthStep _ sn noRoot).trans (congrArg (fun x => M.succ (M.app depth x)) rw'.symm)
  have exactDepth : M.app depth (M.app path j) = k := by
    rcases (read j jTop).mp jC with eq|lt
    · exact eq
    · have low := collapse_succ_le kω lt
      exact (oldHigh (step.symm ▸ low)).elim
  exact ⟨M.app path j,(R.map.2 _ jTop).1,⟨j,jTop,noZero,(R.map.2 _ jTop).2⟩,exactDepth⟩

end IU16410.DouchaMixed

