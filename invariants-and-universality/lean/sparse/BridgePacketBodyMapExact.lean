module
public import BridgePacketBodyShapeExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ForestMenus
open OrdinaryBlocks MenuNormalization OpenMenu CountablePackets
noncomputable section
variable {κ b : Cardinal.{u}} {A B : BridgePacket κ b}

def left (A : BridgePacket κ b) (t : A.tags) := (A.whole t).hasEdge.choose
def right (A : BridgePacket κ b) (t : A.tags) := (A.whole t).hasEdge.choose_spec.choose

theorem edge (A : BridgePacket κ b) (t : A.tags) :
    (A.sys.piece t).Adj (left A t) (right A t) :=
  (A.whole t).hasEdge.choose_spec.choose_spec

def transferTag (f : A.sys.graph →g B.sys.graph) (t : A.tags) : B.tags :=
  InternalSparse.edgePiece B.sys B.acyclic ⟨s(f (left A t),f (right A t)),
    f.map_adj (A.sys.piece_le t (edge A t))⟩

theorem transferTag_edge (f : A.sys.graph →g B.sys.graph) (t : A.tags) :
    (B.sys.piece (transferTag f t)).Adj (f (left A t)) (f (right A t)) :=
  InternalSparse.edgePiece_spec B.sys B.acyclic
    ⟨s(f (left A t),f (right A t)),f.map_adj (A.sys.piece_le t (edge A t))⟩

theorem transferTag_members (f : A.sys.graph →g B.sys.graph) (t : A.tags) :
    B.sys.members (transferTag f t) = f '' A.sys.members t := by
  rw [members_pair B (transferTag_edge f t),members_pair A (edge A t)]
  ext x
  simp

def transfer (f : A.sys.graph →g B.sys.graph) (hf : Function.Injective f) : A.sys.Map B.sys where
  point := ⟨f,hf⟩
  tag := ⟨transferTag f,by
    intro t u h
    have he := (transferTag_members f t).symm.trans ((congrArg B.sys.members h).trans (transferTag_members f u))
    have hs : A.sys.members t ⊆ A.sys.members u := by
      intro x hx
      obtain ⟨y,hy,hyx⟩ := he ▸ (show f x ∈ f '' A.sys.members t from ⟨x,hx,rfl⟩)
      exact (hf hyx) ▸ hy
    exact InternalSparse.tag_unique A.sys A.acyclic (edge A t).ne
      (A.sys.supported (edge A t)).1 (A.sys.supported (edge A t)).2
      (hs (A.sys.supported (edge A t)).1) (hs (A.sys.supported (edge A t)).2)⟩
  mapMem := by
    intro t x hx
    change f x ∈ B.sys.members (transferTag f t)
    rw [transferTag_members]
    exact ⟨x,hx,rfl⟩
  mapEdge := by
    intro t x y h
    have h' := f.map_adj (A.sys.piece_le _ h)
    have hx : f x ∈ B.sys.members (transferTag f t) :=
      (transferTag_members f t).symm ▸ ⟨x,(A.sys.supported h).1,rfl⟩
    have hy : f y ∈ B.sys.members (transferTag f t) :=
      (transferTag_members f t).symm ▸ ⟨y,(A.sys.supported h).2,rfl⟩
    obtain ⟨v,hv⟩ := iSup_adj.mp h'
    have he := InternalSparse.tag_unique B.sys B.acyclic h'.ne
      (B.sys.supported hv).1 (B.sys.supported hv).2 hx hy
    change (B.sys.piece (transferTag f t)).Adj (f x) (f y)
    exact he ▸ hv
  reflectEdge := by
    intro t x y hx hy h
    have hne : x ≠ y := fun he => h.ne (congrArg f he)
    rw [members_pair A (edge A t)] at hx hy
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · rcases Set.mem_insert_iff.mp hy with he|hy
      · exact (hne he.symm).elim
      · exact (Set.mem_singleton_iff.mp hy).symm ▸ edge A t
    · have hx' := Set.mem_singleton_iff.mp hx
      rcases Set.mem_insert_iff.mp hy with hy|hy
      · rw [hx',hy]
        exact (edge A t).symm
      · exact (hne (hx'.trans (Set.mem_singleton_iff.mp hy).symm)).elim

theorem transfer_onto (f : A.sys.graph →g B.sys.graph) (hf : Function.Injective f) :
    OntoMembers (transfer f hf) :=
  transferTag_members f

#print axioms transfer_onto
end
end IU.Root.BlockIncidence.ForestMenus
