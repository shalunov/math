import DouchaExteriorInduction16410

/-! The two actual singleton branches of the signed interval-tree
construction: either no exterior row, or the whole word is a factor window. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric FreeWord
variable {M : ZFCModel.{0}}

private theorem one_index {i : M.obj} (h : M.mem i M.one) : i = M.empty :=
  ((M.mem_succ _ _).mp h).elim (fun a => (M.laws.empty_spec _ a).elim) id

private theorem one_map {A x : M.obj} (h : M.mem x A) :
    ∃ f, M.Map f M.one A ∧ M.app f M.empty = x := by
  obtain ⟨f,map,_,read⟩ := append_map (empty_map A) h
  exact ⟨f,map,map_at map read⟩

/-- Genuine one-node tree with an internal root path and literal original
endpoint products. No positive-length assumption on the original list. -/
theorem singleton_balanced_tree (U : GroupCode M) {B L R n w flags scan : M.obj}
    (hn : M.mem n M.omega) (P : WordScan U w n scan) (ending : M.app scan n = U.id)
    (unit : M.mem U.id B)
    (whole : (∀ i, M.mem i n → M.mem (M.app w i) L) ∨
      (∀ i, M.mem i n → M.mem (M.app w i) R)) :
    BalancedTreeExists M U B L R n w flags scan := by
  have zω := M.laws.infinity.1.1
  have z1 : M.mem M.empty M.one := (M.mem_succ _ _).mpr (.inr rfl)
  have oneω : M.mem M.one M.omega := M.laws.infinity.1.2 _ zω
  obtain ⟨path,Path,readPath⟩ := one_map z1
  obtain ⟨depth,Depth,readDepth⟩ := one_map zω
  obtain ⟨paths,Paths,readPaths⟩ := one_map
    ((M.laws.pair_spec _ _ _).mpr (.inl rfl) : M.mem path (M.singleton path))
  obtain ⟨lo,Lo,readLo⟩ := one_map (collapse_zero_bound hn)
  obtain ⟨hi,Hi,readHi⟩ := one_map ((M.mem_succ _ _).mpr (.inr rfl) : M.mem n (M.succ n))
  obtain ⟨v,V,readV⟩ := one_map unit
  have rootRun : RootRun M M.one path M.empty M.empty path :=
    ⟨zω,Path,readPath,readPath,fun i bad => (M.laws.empty_spec i bad).elim⟩
  have parentCode : InternalParentCode M M.one (M.singleton path) path depth paths := by
    refine ⟨oneω,z1,Path,Depth,Paths,readPath,readDepth,fun _ mi nz => (nz (one_index mi)).elim,
      fun _ mi nz => (nz (one_index mi)).elim,?_⟩
    intro i mi
    rw [one_index mi,readDepth,readPaths]
    exact rootRun
  have T : InternalEvalTreeCode M U B n scan M.one (M.singleton path) path depth paths lo hi v := by
    refine ⟨parentCode,Lo,Hi,V,readLo,readHi,fun _ mi nz => (nz (one_index mi)).elim,?_⟩
    intro i mi
    rw [one_index mi,readLo,readHi,readV,P.start,ending]
    exact (U.unit_law _ U.unit_mem).1
  have row {i t : M.obj} (tn : M.mem t M.one) (r : NodeResidue M M.one depth paths lo hi t i) :
      M.mem i n := insertion_residue_row hn T tn r
  refine ⟨M.one,M.singleton path,path,depth,paths,lo,hi,v,T,?_,?_,?_,?_,?_⟩
  · exact ⟨fun s t _ sm tm _ _ => .inl ((one_index sm).trans (one_index tm).symm),
      fun _ _ sm tm ne _ => (ne (one_index tm)).elim⟩
  · exact fun _ tm ne => (ne (one_index tm)).elim
  · intro t tn
    exact whole.elim (fun all => .inl (fun _ r => all _ (row tn r)))
      (fun all => .inr (fun _ r => all _ (row tn r)))
  · rintro ⟨_,tm,ne⟩
    exact (ne (one_index tm)).elim
  · intro s t sm tm anc
    exact (M.laws.empty_spec _ ((one_index sm) ▸ ancestor_index_lt parentCode sm anc)).elim

end IU16410.DouchaMixed

