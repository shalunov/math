module
public import HighChildTagExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open PacketCut MenuCut
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
local notation "F₀" => closedSystem A
local notation "U₀" => rootedSystem A

def newLeaf (w : Leaf A) : (complete A).Points := (complete A).pointIn (some w) BridgePacket.one

theorem leaf_owned (w : Leaf A) : (newLeaf A w).1 = some w := by
  let z : (complete A).Owned (some w) :=
    ⟨BridgePacket.one,fun h => (by decide : BridgePacket.one ≠ BridgePacket.zero) (Option.some.inj h)⟩
  exact congrArg Sigma.fst ((complete A).point_owned z)

theorem leaf_not_old (w : Leaf A) (x : A.points) : newLeaf A w ≠ (embed A).point x := by
  intro h
  have he := ((leaf_owned A w).symm.trans (congrArg Sigma.fst h)).trans
    (congrArg Sigma.fst ((complete A).point_owned (rootOf A x)))
  cases he

theorem leaf_port (w : Leaf A) :
    (complete A).pointIn (some w) BridgePacket.zero = (embed A).point w.1.val :=
  (complete A).incoming_slot_identification (rootOf A w.1.val) rfl rfl

theorem leaf_base_degree : valency BridgePacket.base.{u}.graph BridgePacket.one.{u} = (1 : Cardinal.{u}) := by
  rw [BridgePacket.base_graph]
  let e : (⊤ : SimpleGraph BridgePacket.V).neighborSet BridgePacket.one ≃ ULift.{u} Unit :=
    Equiv.ofBijective (fun _ => ⟨()⟩) ⟨?_,?_⟩
  · exact (Cardinal.mk_congr e).trans BridgePacket.tag_size
  · rintro ⟨⟨a⟩,ha⟩ ⟨⟨c⟩,hc⟩ _
    cases a <;> cases c <;> first | rfl | exact ((show (⊤ : SimpleGraph BridgePacket.V).Adj BridgePacket.one BridgePacket.one from ha).ne rfl).elim | exact ((show (⊤ : SimpleGraph BridgePacket.V).Adj BridgePacket.one BridgePacket.one from hc).ne rfl).elim
  · intro u
    exact ⟨⟨BridgePacket.zero,by decide⟩,Subsingleton.elim _ _⟩

theorem leaf_degree (w : Leaf A) : valency (U₀).graph (some (newLeaf A w)) = 1 := by
  let z : (complete A).Owned (some w) :=
    ⟨BridgePacket.one,fun h => (by decide : BridgePacket.one ≠ BridgePacket.zero) (Option.some.inj h)⟩
  rw [OrdinaryBlocks.system_graph,old_valency A _ (leaf_not_old A w A.parent)]
  have he : newLeaf A w = ⟨some w,z⟩ := (complete A).point_owned z
  exact (congrArg (valency (F₀).graph) he).trans
    ((closed_degree_exact (complete A) ⟨some w,z⟩ (leaf_no_children A z)).trans leaf_base_degree)

theorem leaf_members (w : Leaf A) :
    (U₀).members ((completeMap A).tag ⟨some w,BridgePacket.tag⟩) =
      {(rootedImage A).point w.1.val,some (newLeaf A w)} := by
  rw [completeMap_onto]
  ext v
  constructor
  · rintro ⟨p,⟨z,_,rfl⟩,rfl⟩
    rcases z with ⟨z⟩
    cases z
    · exact Set.mem_insert_iff.mpr (Or.inl (congrArg some (leaf_port A w)))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl|h
    · exact ⟨(complete A).pointIn (some w) BridgePacket.zero,⟨BridgePacket.zero,Set.mem_univ _,rfl⟩,
        congrArg some (leaf_port A w)⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨newLeaf A w,⟨BridgePacket.one,Set.mem_univ _,rfl⟩,rfl⟩

theorem terminal_leaf (w : Leaf A) {t : OrdinaryBlocks.Tag (augmentGraph A)}
    (ht : some (newLeaf A w) ∈ (U₀).members t) :
    t = (completeMap A).tag ⟨some w,BridgePacket.tag⟩ := by
  let j := (completeMap A).tag ⟨some w,BridgePacket.tag⟩
  have hJ : some (newLeaf A w) ∈ (U₀).members j := by
    rw [leaf_members]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  obtain ⟨x,hx⟩ := ht
  obtain ⟨y,hy⟩ := hJ
  change ((U₀).piece t).Adj (some (newLeaf A w)) x at hx
  change ((U₀).piece j).Adj (some (newLeaf A w)) y at hy
  have hs : ((U₀).graph.neighborSet (some (newLeaf A w))).Subsingleton :=
    Cardinal.mk_le_one_iff_set_subsingleton.mp (leaf_degree A w).le
  have he := hs ((U₀).piece_le t hx) ((U₀).piece_le j hy)
  exact InternalSparse.tag_unique (U₀) (rootFree A) hx.ne
    ((U₀).supported hx).1 ((U₀).supported hx).2 ((U₀).supported hy).1
    (he.symm ▸ ((U₀).supported hy).2)

theorem terminal_shape {x : A.points} {d : DegreeCode κ} (hE : A.exit x = some d)
    {t : OrdinaryBlocks.Tag (augmentGraph A)} (hf : (FullOrientation (U₀) none (rootConn A)).R
      (.inl ((rootedImage A).point x)) (.inr t)) :
    ∃ y, (rootedImage A).point x ≠ y ∧ (U₀).members t = {(rootedImage A).point x,y} ∧
      ∀ j, y ∈ (U₀).members j → j = t := by
  obtain ⟨w,rfl⟩ := high_child_tag_leaf A hE hf
  have hx : (rootedImage A).point x ∈ (U₀).members ((completeMap A).tag ⟨some w,BridgePacket.tag⟩) :=
    actual_wrapper_adj _ _ _ hf
  rw [leaf_members] at hx
  rcases Set.mem_insert_iff.mp hx with he|he
  · refine ⟨some (newLeaf A w),?_,?_,fun j hj => terminal_leaf A w hj⟩
    · intro h
      rw [rootedImage_points] at h
      exact leaf_not_old A w x (Option.some.inj h.symm)
    · exact (leaf_members A w).trans (congrArg (fun z => {z,some (newLeaf A w)} : _ → Set _) he.symm)
  · have h := Set.mem_singleton_iff.mp he
    rw [rootedImage_points] at h
    exact (leaf_not_old A w x (Option.some.inj h.symm)).elim

#print axioms terminal_shape
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
