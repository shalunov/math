import IU13BNativeSynchronizedBranchDescent
import IU13BNativeSynchronizedInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}}

private theorem wf_blocks_internal_descent {S H R : M.obj} (sm : M.Map S M.omega H)
    (wf : InternallyWellFounded M H R) :
    ¬∀ n, M.mem n M.omega → M.atPair R (M.app S (M.succ n)) (M.app S n) := by
  intro desc
  obtain ⟨B,b⟩ := M.cut H (push S (M.env M.omega))
    (fun s => ∃ n, M.mem n (s 2) ∧ M.atPair (s 1) n (s 0)) (by sets16410)
  change ∀ x, M.mem x B ↔ M.mem x H ∧ ∃ n, M.mem n M.omega ∧ M.atPair S n x at b
  have seen (n) (nw : M.mem n M.omega) :
      M.mem (M.app S n) B := (b _).mpr ⟨(sm.2 _ nw).1,n,nw,(sm.2 _ nw).2⟩
  obtain ⟨x,hx,no⟩ := wf B (fun i hi => ((b i).mp hi).1)
    ⟨_,seen M.empty M.laws.infinity.1.1⟩
  obtain ⟨_,n,nw,at'⟩ := (b _).mp hx
  exact no _ (seen _ (M.laws.infinity.1.2 _ nw)) ((map_at sm at') ▸ desc n nw)

/-- Two typed packed trees disjoint on old displayed real pairs cannot
overlap over new real pairs in any original receiving inclusion. -/
theorem packed_game_nonoverlap_check {κ T U : M.obj} (e : Inclusion M E)
    (t : PackedTracks M κ T) (u : PackedTracks M κ U)
    (tc : PackedClosedUnderCuts M T) (uc : PackedClosedUnderCuts M U)
    (no : ∀ l r, real M l → real M r →
      ¬(PackedGameBranch M κ T l r ∧ PackedGameBranch M κ U l r)) :
    ∀ l r,
      ¬(PackedGameBranch E (e.j κ) (e.j T) l r ∧ PackedGameBranch E (e.j κ) (e.j U) l r) := by
  obtain ⟨H,h⟩ := actual_synchronized_tree M T U
  obtain ⟨R,r⟩ := actual_synchronized_next M H
  have wf := actual_synchronized_wf h r t u tc uc no
  intro l p ⟨pos,neg⟩
  obtain ⟨S,sm,desc⟩ := actual_synchronized_branch_descent
    (synchronized_stock_image e t u h) (synchronized_relation_image e h r)
    (packed_tracks_image e t) (packed_tracks_image e u) pos neg
  exact wf_blocks_internal_descent sm (well_founded_check_image e wf) desc

/-- Same original ordinal game projections, with their actual
rank/read-product certificates retained; no claim of exhaustiveness. -/
theorem ordinal_game_nonoverlap_check
    {π κ F d G a C D : M.obj} (grid : Grid M π)
    (t : OrdinalGameTree M F d κ C) (u : OrdinalGameTree M G a κ D)
    (no : ∀ l r, real M l → real M r →
      ¬(GameTreeProjects M π κ C l r ∧ GameTreeProjects M π κ D l r))
    (e : Inclusion M E) :
    ∀ l r,
      ¬(GameTreeProjects E (e.j π) (e.j κ) (e.j C) l r ∧
        GameTreeProjects E (e.j π) (e.j κ) (e.j D) l r) := by
  obtain ⟨_,_,_,_,_,_,ru,rv,cv⟩ := t
  obtain ⟨_,_,_,_,_,_,su,sv,dv⟩ := u
  obtain ⟨T,t⟩ := exists_packedGameTree M π C
  obtain ⟨U,u⟩ := exists_packedGameTree M π D
  have home := packed_game_nonoverlap_check e (packed_tracks ru rv cv t) (packed_tracks su sv dv u)
    (actual_packed_closed_under_cuts ru rv cv t) (actual_packed_closed_under_cuts su sv dv u)
    (fun l r lr rr h => no _ _ lr rr ⟨(packedGameBranch_iff grid t).mp h.1,(packedGameBranch_iff grid u).mp h.2⟩)
  intro l p ⟨pos,neg⟩
  have g := grid_up grid e
  exact home _ _ ⟨(packedGameBranch_iff g (packedGameTree_check_any e t)).mpr pos,
    (packedGameBranch_iff g (packedGameTree_check_any e u)).mpr neg⟩

end IU13B1.NativeProjection

