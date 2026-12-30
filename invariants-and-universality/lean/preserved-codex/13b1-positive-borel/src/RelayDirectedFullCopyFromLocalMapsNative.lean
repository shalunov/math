import RelayDirectedFullCopyElementaryNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def ActualDirectedCopyEval (M : ZFCModel.{0}) (B N B' x y : M.obj) :=
  ∃ i f g h a b, M.atPair B i f ∧ M.atPair N i g ∧ M.atPair B' i h ∧
    M.atPair f a x ∧ M.atPair g a b ∧ M.atPair h b y

theorem actual_full_directed_copy_from_local_elementary_maps
    {I O L J T C B A U L' J' T' C' B' A' U' N F i₀ : M.obj}
    (dr : CodedDirected M I O) (d : ActualDirectedElementaryDiagram M I O L J)
    (mount : ActualDirectedLimitMount M I O L J T C B)
    (d' : ActualDirectedElementaryDiagram M I O L' J')
    (mount' : ActualDirectedLimitMount M I O L' J' T' C' B')
    (lm : M.Map L I U) (bd : ∀ i, M.mem i I → M.sub (M.app L i) A)
    (lm' : M.Map L' I U') (bd' : ∀ i, M.mem i I → M.sub (M.app L' i) A')
    (i₀I : M.mem i₀ I) (nm : M.Map N I F)
    (nMap : ∀ i, M.mem i I → Elementary M (M.app L i) (M.app L' i) (M.app N i))
    (natural : ∀ i k f g a, M.mem i I → M.mem k I → M.atPair O i k →
      StageArrow M J i k f → StageArrow M J' i k g → M.mem a (M.app L i) →
      M.app (M.app N k) (M.app f a) = M.app g (M.app (M.app N i) a)) :
    ∃ k, Elementary M T T' k ∧
      ∀ i, M.mem i I → ∀ a, M.mem a (M.app L i) →
        M.app k (M.app (M.app B i) a) = M.app (M.app B' i) (M.app (M.app N i) a) := by
  have get {x y : M.obj} (r : ActualDirectedCopyEval M B N B' x y) :
      ∃ i a, M.mem i I ∧ M.mem a (M.app L i) ∧ M.app (M.app B i) a = x ∧
        M.app (M.app B' i) (M.app (M.app N i) a) = y := by
    obtain ⟨i,f,g,h,a,b,if',ig,ih,ax,ab,by'⟩ := r
    have ii := (pair_domain mount.maps if').1
    rw [← map_at mount.maps if'] at ax
    rw [← map_at nm ig] at ab
    rw [← map_at mount'.maps ih] at by'
    exact ⟨i,a,ii,(pair_domain (mount.stage _ ii).1.map ax).1,
      map_at (mount.stage _ ii).1.map ax,
      (congrArg (M.app (M.app B' i)) (map_at (nMap _ ii).1 ab)).trans
        (map_at (mount'.stage _ ii).1.map by')⟩
  have package i a (ii : M.mem i I) (ai : M.mem a (M.app L i)) :
      ActualDirectedCopyEval M B N B' (M.app (M.app B i) a)
        (M.app (M.app B' i) (M.app (M.app N i) a)) :=
    ⟨i,_,_,_,a,_,(mount.maps.2 _ ii).2,(nm.2 _ ii).2,(mount'.maps.2 _ ii).2,
      ((mount.stage _ ii).1.map.2 _ ai).2,((nMap _ ii).1.2 _ ai).2,
      ((mount'.stage _ ii).1.map.2 _ ((nMap _ ii).1.2 _ ai).1).2⟩
  obtain ⟨K,kr⟩ := M.relate T T' (push B (push N (M.env B')))
    (fun q => ActualDirectedCopyEval M (q 2) (q 3) (q 4) (q 0) (q 1))
    (by unfold ActualDirectedCopyEval; sets16410)
  change M.Rel T T' K (ActualDirectedCopyEval M B N B') at kr
  have pushCopy {i l a : M.obj} (ii : M.mem i I) (li : M.mem l I) (il : M.atPair O i l)
      (ai : M.mem a (M.app L i)) :
      ∃ a', M.mem a' (M.app L l) ∧ M.app (M.app B l) a' = M.app (M.app B i) a ∧
        M.app (M.app B' l) (M.app (M.app N l) a') = M.app (M.app B' i) (M.app (M.app N i) a) := by
    obtain ⟨f,ff⟩ := d.arrow _ _ ii li il
    obtain ⟨g,gg⟩ := d'.arrow _ _ ii li il
    exact ⟨_,((d.admissible _ _ _ ii li il ff).1.2 _ ai).1,
      mount.commute _ _ _ _ ii li il ff ai,
      (congrArg (M.app (M.app B' l)) (natural _ _ _ _ _ ii li il ff gg ai)).trans
        (mount'.commute _ _ _ _ ii li il gg ((nMap _ ii).1.2 _ ai).1)⟩
  obtain ⟨km,kread⟩ := kr.map (by
    intro x xt
    obtain ⟨i,a,ii,ai,ax⟩ := mount.cover _ xt
    have ni := (nMap _ ii).1.2 _ ai
    refine ⟨_,((mount'.stage _ ii).1.map.2 _ ni.1).1,ax ▸ package _ _ ii ai,?_⟩
    intro y _ xy
    obtain ⟨j,b,ji,bj,bx,by'⟩ := get xy
    obtain ⟨l,li,il,jl⟩ := dr.directed _ _ ii ji
    obtain ⟨a',aa,aa',an⟩ := pushCopy ii li il ai
    obtain ⟨b',bb,bb',bn⟩ := pushCopy ji li jl bj
    have same := (bb'.trans bx).trans (aa'.trans ax).symm
    have bm := (mount.stage _ li).1.map
    have xeq := ((mount.stage _ li).2 _ _ _ _ (bm.2 _ bb).2 (bm.2 _ aa).2).1.mpr same
    rw [xeq] at bn
    exact by'.symm.trans (bn.symm.trans an))
  let _ := kread
  have kEval i (ii : M.mem i I) a (ai : M.mem a (M.app L i)) :
      M.app K (M.app (M.app B i) a) =
        M.app (M.app B' i) (M.app (M.app N i) a) := by
    exact map_at km ((kr.2 _ _ ((mount.stage _ ii).1.map.2 _ ai).1
      ((mount'.stage _ ii).1.map.2 _ ((nMap _ ii).1.2 _ ai).1).1).mpr (package _ _ ii ai))
  refine ⟨K,actual_directed_commuting_copy_elementary dr d mount lm bd i₀I km ?_,kEval⟩
  intro i ii
  obtain ⟨q,qe,read⟩ := actual_elementary_composition (nMap _ ii)
    (actual_directed_limit_mount_elementary dr d' mount' lm' bd' ii)
  exact ⟨q,qe,fun a ai => (read _ ai).trans (kEval _ ii _ ai).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
