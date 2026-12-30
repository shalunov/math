import RelaySelectedRigidNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private def SelectedMountPair (M : ZFCModel.{0}) (I B B' x y : M.obj) :=
  ∃ i a b c, M.mem i I ∧ M.atPair B i b ∧ M.atPair B' i c ∧
    M.atPair b a x ∧ M.atPair c a y

/-- A common stage representative relates the two targets. Directedness
makes membership independent of the representatives, and rigidity then
identifies the targets and the entire chart rosters. -/
theorem actual_selected_mount_unique {I O L J T C B T' C' B' : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J)
    (mt : ActualDirectedLimitMount M I O L J T C B)
    (mt' : ActualDirectedLimitMount M I O L J T' C' B')
    (tx : M.isTrans T) (ty : M.isTrans T') : T = T' ∧ B = B' := by
  obtain ⟨R,r⟩ := M.relate T T' (push I (push B (M.env B')))
    (fun q => SelectedMountPair M (q 2) (q 3) (q 4) (q 0) (q 1))
    (by unfold SelectedMountPair; sets16410)
  change M.Rel T T' R (SelectedMountPair M I B B') at r
  have pair i (ii : M.mem i I) a (ai : M.mem a (M.app L i)) :
      SelectedMountPair M I B B' (M.app (M.app B i) a) (M.app (M.app B' i) a) :=
    ⟨i,a,_,_,ii,(mt.maps.2 _ ii).2,(mt'.maps.2 _ ii).2,
      ((mt.stage _ ii).1.map.2 _ ai).2,((mt'.stage _ ii).1.map.2 _ ai).2⟩
  have unpack x y (xy : SelectedMountPair M I B B' x y) :
      ∃ i a, M.mem i I ∧ M.mem a (M.app L i) ∧
        M.app (M.app B i) a = x ∧ M.app (M.app B' i) a = y := by
    obtain ⟨i,a,b,c,ii,ib,ic,ax,ay⟩ := xy
    rw [← map_at mt.maps ib] at ax
    rw [← map_at mt'.maps ic] at ay
    have bm := (mt.stage _ ii).1.map
    exact ⟨i,a,ii,(pair_domain bm ax).1,map_at bm ax,map_at (mt'.stage _ ii).1.map ay⟩
  have left x (xt : M.mem x T) : ∃ y, M.mem y T' ∧ SelectedMountPair M I B B' x y := by
    obtain ⟨i,a,ii,ai,rfl⟩ := mt.cover _ xt
    exact ⟨_,((mt'.stage _ ii).1.map.2 _ ai).1,pair _ ii _ ai⟩
  have right y (yt : M.mem y T') : ∃ x, M.mem x T ∧ SelectedMountPair M I B B' x y := by
    obtain ⟨i,a,ii,ai,rfl⟩ := mt'.cover _ yt
    exact ⟨_,((mt.stage _ ii).1.map.2 _ ai).1,pair _ ii _ ai⟩
  have atoms x y u v (xy : SelectedMountPair M I B B' x y)
      (uv : SelectedMountPair M I B B' u v) : M.mem x u ↔ M.mem y v := by
    obtain ⟨i,a,ii,ai,ax,ay⟩ := unpack _ _ xy
    obtain ⟨j,b,ji,bj,bu,bv⟩ := unpack _ _ uv
    obtain ⟨k,ki,ik,jk⟩ := dr.directed _ _ ii ji
    obtain ⟨f,ff⟩ := d.arrow _ _ ii ki ik
    obtain ⟨g,gg⟩ := d.arrow _ _ ji ki jk
    have ak := ((d.admissible _ _ _ ii ki ik ff).1.2 _ ai).1
    have bk := ((d.admissible _ _ _ ji ki jk gg).1.2 _ bj).1
    have m := mt.stage _ ki
    have n := mt'.stage _ ki
    have old := (m.2 _ _ _ _ (m.1.map.2 _ ak).2 (m.1.map.2 _ bk).2).2
    have new := (n.2 _ _ _ _ (n.1.map.2 _ ak).2 (n.1.map.2 _ bk).2).2
    rw [mt.commute _ _ _ _ ii ki ik ff ai,mt.commute _ _ _ _ ji ki jk gg bj,ax,bu] at old
    rw [mt'.commute _ _ _ _ ii ki ik ff ai,mt'.commute _ _ _ _ ji ki jk gg bj,ay,bv] at new
    exact old.symm.trans new
  obtain ⟨eq,agree⟩ := actual_selected_rigid tx ty r left right
    (fun x y u v _ _ _ _ => atoms x y u v)
  have same i (ii : M.mem i I) : M.app B i = M.app B' i := by
    have m := (mt.stage _ ii).1.map
    have n := (mt'.stage _ ii).1.map
    have n' : M.Map (M.app B' i) (M.app L i) T := by rw [eq]; exact n
    exact M.map_ext m n' (fun _ ai => agree _ _ (m.2 _ ai).1 (n.2 _ ai).1 (pair _ ii _ ai))
  have bm : M.Map B' I C := by
    refine ⟨mt'.maps.1,?_⟩
    intro i ii
    exact ⟨(same _ ii) ▸ (mt.maps.2 _ ii).1,(mt'.maps.2 _ ii).2⟩
  exact ⟨eq,M.map_ext mt.maps bm same⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
