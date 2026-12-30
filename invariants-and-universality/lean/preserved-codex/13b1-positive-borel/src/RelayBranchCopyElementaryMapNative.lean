import RelayActualBranchProviderNative
import RelayDirectedFullCopyElementaryNative
import RelayLimitInternalTupleMountNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

private def BranchRead (M : ZFCModel.{0}) (B G x y : M.obj) :=
  ∃ i f g a, M.atPair B i f ∧ M.atPair G i g ∧ M.atPair f a x ∧ M.atPair g a y

private theorem branch_directed_order (M : ZFCModel.{0}) :
    ∃ O, CodedDirected M M.omega O ∧
      ∀ i j, M.mem i M.omega → M.mem j M.omega → (M.atPair O i j ↔ StageLE M i j) := by
  obtain ⟨O,o⟩ := M.relate M.omega M.omega (M.env M.omega)
    (fun s => StageLE M (s 0) (s 1)) (by unfold StageLE; sets16410)
  change M.Rel M.omega M.omega O (StageLE M) at o
  have get i j (ij : M.atPair O i j) : M.mem i M.omega ∧ M.mem j M.omega ∧ StageLE M i j := by
    obtain ⟨a,b,aw,bw,eq⟩ := o.1 _ ij
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact ⟨aw,bw,(o.2 _ _ aw bw).mp ij⟩
  refine ⟨O,⟨fun _ iw => (o.2 _ _ iw iw).mpr (.inl rfl),?_,?_⟩,o.2⟩
  · intro i j k ij jk
    obtain ⟨iw,_,a⟩ := get _ _ ij
    obtain ⟨_,kw,b⟩ := get _ _ jk
    exact (o.2 _ _ iw kw).mpr (stageLE_trans kw a b)
  · intro i j iw jw
    obtain ⟨k,kw,ik,jk⟩ := stages_have_join iw jw
    exact ⟨k,kw,(o.2 _ _ iw kw).mpr ik,(o.2 _ _ jw kw).mpr jk⟩

/-- The elementary map out of any supplied mount of the copied branch.
Its graph is uniquely determined on the entire carrier by the stage
equations. No collapse or branch-to-limit construction is used here. -/
theorem actual_branch_copy_elementary_map {L J T C B Q W G U A : M.obj}
    (d : ActualElementaryDiagram M L J)
    (mount : ActualLimitMount M L J T C B)
    (copy : ActualBranchCopy M L J Q W G)
    (lm : M.Map L M.omega U) (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A) :
    ∃ k, Elementary M T Q k ∧
      (∀ i, M.mem i M.omega → ∀ a, M.mem a (M.app L i) →
        M.app k (M.app (M.app B i) a) = M.app (M.app G i) a) ∧
      ∀ h, M.Map h T Q → (∀ i, M.mem i M.omega → ∀ a, M.mem a (M.app L i) →
        M.app h (M.app (M.app B i) a) = M.app (M.app G i) a) → h = k := by
  obtain ⟨O,dr,ord⟩ := branch_directed_order M
  have dd : ActualDirectedElementaryDiagram M M.omega O L J :=
    ⟨d.ranks,fun _ _ iw jw ij => d.arrow _ _ iw jw ((ord _ _ iw jw).mp ij),
      fun _ _ _ iw jw ij => d.admissible _ _ _ iw jw ((ord _ _ iw jw).mp ij),d.unique,
      fun _ _ _ _ _ _ iw jw kw ij jk => d.cocycle _ _ _ _ _ _ iw jw kw
        ((ord _ _ iw jw).mp ij) ((ord _ _ jw kw).mp jk)⟩
  have dm : ActualDirectedLimitMount M M.omega O L J T C B :=
    ⟨mount.maps,mount.stage,fun _ _ _ _ iw jw ij =>
      mount.commute _ _ _ _ iw jw ((ord _ _ iw jw).mp ij),mount.cover⟩
  obtain ⟨k,r⟩ := M.relate T Q (push B (M.env G))
    (fun s => BranchRead M (s 2) (s 3) (s 0) (s 1)) (by unfold BranchRead; sets16410)
  change M.Rel T Q k (BranchRead M B G) at r
  have put i a (iw : M.mem i M.omega) (ai : M.mem a (M.app L i)) :
      BranchRead M B G (M.app (M.app B i) a) (M.app (M.app G i) a) :=
    ⟨i,_,_,a,(mount.maps.2 _ iw).2,(copy.maps.2 _ iw).2,
      ((mount.stage _ iw).1.map.2 _ ai).2,((copy.stage _ iw).1.2 _ ai).2⟩
  obtain ⟨km,_⟩ := r.map (by
    intro x xt
    obtain ⟨i,a,iw,ai,ax⟩ := mount.cover _ xt
    refine ⟨_,((copy.stage _ iw).1.2 _ ai).1,ax ▸ put _ _ iw ai,?_⟩
    rintro y _ ⟨j,f,g,b,jf,jg,bx,by'⟩
    have jw := (pair_domain mount.maps jf).1
    rw [← map_at mount.maps jf] at bx
    rw [← map_at copy.maps jg] at by'
    have bj := (pair_domain (mount.stage _ jw).1.map bx).1
    obtain ⟨l,lw,il,jl⟩ := stages_have_join iw jw
    obtain ⟨u,uu⟩ := d.arrow _ _ iw lw il
    obtain ⟨v,vv⟩ := d.arrow _ _ jw lw jl
    have ua := (d.admissible _ _ _ iw lw il uu).1.2 _ ai
    have vb := (d.admissible _ _ _ jw lw jl vv).1.2 _ bj
    have bm := (mount.stage _ lw).1.map
    have eq := ((mount.stage _ lw).2 _ _ _ _ (bm.2 _ vb.1).2 (bm.2 _ ua.1).2).1.mpr
      (((mount.commute _ _ _ _ jw lw jl vv bj).trans (map_at (mount.stage _ jw).1.map bx)).trans
        ((mount.commute _ _ _ _ iw lw il uu ai).trans ax).symm)
    rw [← map_at (copy.stage _ jw).1 by',← copy.commute _ _ _ _ jw lw jl vv bj,eq,
      copy.commute _ _ _ _ iw lw il uu ai])
  have read i (iw : M.mem i M.omega) a (ai : M.mem a (M.app L i)) :
      M.app k (M.app (M.app B i) a) = M.app (M.app G i) a :=
    map_at km ((r.2 _ _ ((mount.stage _ iw).1.map.2 _ ai).1
      ((copy.stage _ iw).1.2 _ ai).1).mpr (put _ _ iw ai))
  refine ⟨k,actual_directed_commuting_copy_elementary dr dd dm lm bd M.laws.infinity.1.1 km
    (fun _ iw => ⟨_,copy.stage _ iw,fun _ ai => (read _ iw _ ai).symm⟩),read,?_⟩
  intro h hm ev
  have eq x (xt : M.mem x T) : M.app h x = M.app k x := by
    obtain ⟨i,a,iw,ai,rfl⟩ := mount.cover _ xt
    exact (ev _ iw _ ai).trans (read _ iw _ ai).symm
  apply M.laws.ext
  intro z
  constructor
  · intro zh
    obtain ⟨x,xt,rfl⟩ := hm.1 _ zh
    rw [eq _ xt]
    exact (km.2 _ xt).2
  · intro zk
    obtain ⟨x,xt,rfl⟩ := km.1 _ zk
    rw [← eq _ xt]
    exact (hm.2 _ xt).2

end IU13B2.Dyadic.InternalTree.Loom
