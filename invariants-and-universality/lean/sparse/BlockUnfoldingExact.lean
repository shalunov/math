module
public import InternalSparseBlocks
public import SingularSparseConnector
public import PacketReadbackExact
public import ConnectedExactPackets
public import ForestUnfoldingExact
public import SplitCompleteWitness

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.PacketPool
open CountablePackets
noncomputable section

variable {I J : Type u} {X B : I → Type u} {Y C : J → Type u}

def fiber (i : I) : X i ↪ (Σ j,X j) :=
  ⟨Sigma.mk i,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

def pool (S : ∀ i, System (X i) (B i)) : System (Σ i,X i) (Σ i,B i) where
  members b := fiber b.1 '' (S b.1).members b.2
  piece b := ((S b.1).piece b.2).map (fiber b.1)
  supported := by
    intro b x y h
    obtain ⟨z,w,hz,hx,hy⟩ := (map_adj (fiber b.1) _ _ _).mp h
    exact ⟨⟨z,((S _).supported hz).1,hx⟩,⟨w,((S _).supported hz).2,hy⟩⟩

theorem pool_graph (S : ∀ i, System (X i) (B i)) :
    (pool S).graph = sigmaGraph (fun i => (S i).graph) := by
  ext x y
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,hb⟩ := iSup_adj.mp h
    obtain ⟨z,w,hzw,hx,hy⟩ := (map_adj (fiber i) _ _ _).mp hb
    rw [← hx,← hy]
    exact ⟨rfl,iSup_adj.mpr ⟨b,hzw⟩⟩
  · rintro ⟨h,ha⟩
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    change i = j at h
    subst j
    obtain ⟨b,hb⟩ := iSup_adj.mp ha
    exact iSup_adj.mpr ⟨⟨i,b⟩,(map_adj (fiber i) _ _ _).mpr ⟨x,y,hb,rfl,rfl⟩⟩

def incidenceIso (S : ∀ i, System (X i) (B i)) :
    (pool S).incidence ≃g sigmaGraph (fun i => (S i).incidence) where
  toFun
    | .inl ⟨i,x⟩ => ⟨i,.inl x⟩
    | .inr ⟨i,b⟩ => ⟨i,.inr b⟩
  invFun
    | ⟨i,.inl x⟩ => .inl ⟨i,x⟩
    | ⟨i,.inr b⟩ => .inr ⟨i,b⟩
  left_inv := by rintro (⟨i,x⟩|⟨i,b⟩) <;> rfl
  right_inv := by rintro ⟨i,(x|b)⟩ <;> rfl
  map_rel_iff' := by
    rintro (⟨i,x⟩|⟨i,b⟩) (⟨j,y⟩|⟨j,c⟩)
    · constructor
      · rintro ⟨he,hh⟩
        change i = j at he
        subst j
        exact hh
      · exact False.elim
    · constructor
      · rintro ⟨h,hm⟩
        change i = j at h
        subst j
        exact ⟨x,hm,rfl⟩
      · rintro ⟨z,hz,h⟩
        have he : j = i := congrArg Sigma.fst h
        subst j
        have hz' : z = x := eq_of_heq (Sigma.mk.inj h).2
        exact ⟨rfl,hz' ▸ hz⟩
    · constructor
      · rintro ⟨h,hm⟩
        change i = j at h
        subst j
        exact ⟨y,hm,rfl⟩
      · rintro ⟨z,hz,h⟩
        have he : i = j := congrArg Sigma.fst h
        subst j
        have hz' : z = y := eq_of_heq (Sigma.mk.inj h).2
        exact ⟨rfl,hz' ▸ hz⟩
    · constructor
      · rintro ⟨he,hh⟩
        change i = j at he
        subst j
        exact hh
      · exact False.elim

theorem pool_nonsep (S : ∀ i, System (X i) (B i))
    (h : ∀ i b, OrdinaryBlocks.Nonseparable ((S i).piece b)) :
    ∀ b, OrdinaryBlocks.Nonseparable ((pool S).piece b) :=
  fun b => InternalSparse.SplitCompletion.nonseparable_map (fiber b.1) (h b.1 b.2)

theorem pool_countable (S : ∀ i, System (X i) (B i))
    (h : ∀ i b, Cardinal.mk ((S i).members b) ≤ ℵ₀) :
    ∀ b, Cardinal.mk ((pool S).members b) ≤ ℵ₀ :=
  fun b => Cardinal.mk_image_le.trans (h b.1 b.2)

theorem pool_mem_iff (S : ∀ i, System (X i) (B i)) (i : I) (x : X i) (b : B i) :
    (⟨i,x⟩ : Σ j,X j) ∈ (pool S).members ⟨i,b⟩ ↔ x ∈ (S i).members b := by
  constructor
  · rintro ⟨x',hx,he⟩
    exact (fiber i).injective he ▸ hx
  · exact fun hx => ⟨x,hx,rfl⟩

theorem pool_adj_iff (S : ∀ i, System (X i) (B i)) (i : I) (x y : X i) (b : B i) :
    ((pool S).piece ⟨i,b⟩).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ ((S i).piece b).Adj x y := by
  constructor
  · intro h
    obtain ⟨z,w,h,hx,hy⟩ := (map_adj (fiber i) _ _ _).mp h
    exact (fiber i).injective hx ▸ (fiber i).injective hy ▸ h
  · exact fun h => (map_adj (fiber i) _ _ _).mpr ⟨x,y,h,rfl,rfl⟩

def sigmaInj (m : I ↪ J) (e : ∀ i, X i ↪ Y (m i)) : (Σ i,X i) ↪ (Σ j,Y j) :=
  ⟨fun x => ⟨m x.1,e x.1 x.2⟩,by
    rintro ⟨i,x⟩ ⟨j,y⟩ hh
    have h : i = j := m.injective (congrArg Sigma.fst hh)
    subst j
    have hh' : (⟨m i,e i x⟩ : Σ j,Y j) = ⟨m i,e i y⟩ := hh
    have hxy : x = y := (e i).injective (eq_of_heq (Sigma.mk.inj hh').2)
    exact congrArg (Sigma.mk i) hxy⟩

def pooledMap {S : ∀ i, System (X i) (B i)} {T : ∀ j, System (Y j) (C j)}
    (m : I ↪ J) (e : ∀ i, (S i).Map (T (m i))) : (pool S).Map (pool T) where
  point := sigmaInj m fun i => (e i).point
  tag := sigmaInj m fun i => (e i).tag
  mapMem := by
    rintro ⟨i,b⟩ x ⟨z,hz,rfl⟩
    exact (pool_mem_iff T (m i) _ _).mpr ((e i).mapMem hz)
  mapEdge := by
    rintro ⟨i,b⟩ x y h
    obtain ⟨z,w,hzw,hx,hy⟩ := (map_adj (fiber i) _ _ _).mp h
    change Sigma.mk i z = x at hx
    change Sigma.mk i w = y at hy
    subst x
    subst y
    exact (pool_adj_iff T (m i) _ _ _).mpr ((e i).mapEdge hzw)
  reflectEdge := by
    rintro ⟨i,b⟩ x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩ h
    exact (pool_adj_iff S i z w b).mpr ((e i).reflectEdge hz hw
      ((pool_adj_iff T (m i) _ _ _).mp h))

theorem pooledMap_onto {S : ∀ i, System (X i) (B i)} {T : ∀ j, System (Y j) (C j)}
    (m : I ↪ J) (e : ∀ i, (S i).Map (T (m i))) (h : ∀ i, OntoMembers (e i)) :
    OntoMembers (pooledMap m e) := by
  rintro ⟨i,b⟩
  apply Set.Subset.antisymm
  · change (fiber (m i) '' (T (m i)).members ((e i).tag b)) ⊆ _
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := h i b ▸ hz
    exact ⟨⟨i,w⟩,⟨w,hw,rfl⟩,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (pooledMap m e).mapMem hz

theorem onto_piece_exact {X B Y C : Type u} {S : System X B} {T : System Y C}
    (e : S.Map T) (hO : OntoMembers e) (b : B) :
    (S.piece b).map e.point = T.piece (e.tag b) := by
  ext x y
  constructor
  · intro h
    obtain ⟨z,w,h,hx,hy⟩ := (map_adj e.point _ _ _).mp h
    exact hx ▸ hy ▸ e.mapEdge h
  · intro h
    obtain ⟨x',hx',rfl⟩ := hO b ▸ (T.supported h).1
    obtain ⟨y',hy',rfl⟩ := hO b ▸ (T.supported h).2
    exact (map_adj e.point _ _ _).mpr ⟨x',y',e.reflectEdge hx' hy' h,rfl,rfl⟩

#print axioms pool_graph
#print axioms incidenceIso
#print axioms pooledMap_onto
#print axioms onto_piece_exact

end
end IU.Root.BlockIncidence.PacketPool

@[expose] public section
open scoped Cardinal
open SimpleGraph
namespace IU.Root.BlockIncidence.PacketTheorem
open OrdinaryBlocks PacketSource FrameSource PacketEncode PacketReceiver PacketJoin
open PacketPool CountablePackets ForestHost

noncomputable section
variable {V W : Type u}

def HasCountableBlocks (G : SimpleGraph V) : Prop :=
  ∀ K : SimpleGraph V, IsMaximalBlock G K → Cardinal.mk K.support ≤ ℵ₀

theorem induced_countable_blocks {G : SimpleGraph V} (h : HasCountableBlocks G) (A : Set V) :
    HasCountableBlocks (G.induce A) := by
  intro K hK
  let f : ↑A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hN := InternalSparse.SplitCompletion.nonseparable_map f hK.2.1
  have hm : K.map f ≤ G := by
    intro x y hx
    obtain ⟨z,w,hw,hx,hy⟩ := (map_adj f _ _ _).mp hx
    exact hx ▸ hy ▸ (hK.1 hw : G.Adj z.val w.val)
  obtain ⟨x,y,hxy⟩ := hN.hasEdge
  let e : G.edgeSet := ⟨s(x,y),hm hxy⟩
  have hp : K.map f ≤ OrdinaryBlocks.piece G (tag G e) :=
    nonseparable_le_piece G hm hN hxy
  let F (x : K.support) : (OrdinaryBlocks.piece G (tag G e)).support :=
    ⟨f x.val, SimpleGraph.support_mono hp (by rw [SimpleGraph.support_map]; exact ⟨x.val,x.property,rfl⟩)⟩
  exact (Cardinal.mk_le_of_injective (f := F) (fun _ _ he =>
    Subtype.ext (f.injective (congrArg (fun p : (OrdinaryBlocks.piece G (tag G e)).support => p.val) he)))).trans
    (h _ (piece_maximal G _))

theorem tag_card_le {κ : Cardinal.{u}} (G : SimpleGraph V) (hκ : ℵ₀ ≤ κ)
    (hV : Cardinal.mk V ≤ κ) : Cardinal.mk (OrdinaryBlocks.Tag G) ≤ κ := by
  have hE : Cardinal.mk G.edgeSet ≤ Cardinal.mk (Sym2 V) := Cardinal.mk_subtype_le _
  have hS : Cardinal.mk (Sym2 V) ≤ Cardinal.mk (V × V) :=
    Cardinal.mk_le_of_surjective (f := fun p : V × V => s(p.1,p.2)) (by
      intro y
      induction y using Sym2.inductionOn with
      | hf a b => exact ⟨(a,b),rfl⟩)
  have hP : Cardinal.mk (V × V) ≤ κ := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact (mul_le_mul' hV hV).trans_eq (Cardinal.mul_eq_self hκ)
  exact (Cardinal.mk_le_of_surjective (f := tag G) (fun y => tag_representative G y)).trans
    (hE.trans (hS.trans hP))

structure EncodedComponent (κ : Cardinal.{u}) (G : SimpleGraph V) where
  verts : Type u
  graph : SimpleGraph verts
  size : Cardinal.mk verts ≤ κ
  acyclic : CycleFree graph
  strict : ∀ x, valency graph x < κ
  reads : ∀ {W : Type u} (H : SimpleGraph W) (f : graph →g H),
    Function.Injective f → PreservesValency graph H f →
    ∃ (r : W) (e : (OrdinaryBlocks.system G).Map (receiverGraft H r).gluedSystem),
      OntoMembers e ∧ PreservesEDist (OrdinaryBlocks.system G).graph (receiverGraft H r).gluedSystem.graph e.point ∧
      PreservesValency (OrdinaryBlocks.system G).graph (receiverGraft H r).gluedSystem.graph e.point ∧
      (∀ x, valency (OrdinaryBlocks.system G).graph x ≤ ℵ₀ →
        FillsStar (OrdinaryBlocks.system G).graph (receiverGraft H r).gluedSystem.graph e.point x)

def encodeComponent {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (G : SimpleGraph V)
    (hConn : G.Connected) (hCnt : HasCountableBlocks G) (hV : Cardinal.mk V ≤ κ)
    (hDeg : ∀ x, valency G x < κ) : EncodedComponent κ G := by
  let S := OrdinaryBlocks.system G
  have hEq : S.graph = G := system_graph G
  have hSC : S.graph.Preconnected := hEq.symm ▸ hConn.preconnected
  have hN (b : OrdinaryBlocks.Tag G) : (S.members b).Nonempty := by
    obtain ⟨x,_,hx,_,_⟩ := tag_two_points G b
    exact ⟨x,hx⟩
  have hInc := WitnessDecoder.incidence_preconnected S hSC hN
  let root := hConn.nonempty.some
  have hCount (b : OrdinaryBlocks.Tag G) : Cardinal.mk (S.members b) ≤ ℵ₀ :=
    hCnt _ (piece_maximal G b)
  let hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y :=
    InternalSparse.SplitCompletion.trueBlock_sup_hasNeighborhood G
  let num := numbering (root := root) (hConn := hInc) hCount hNZ
  let T := frame num hNZ
  have hs := frame_exists_genuine num hκ hV (tag_card_le G hκ.le hV)
    (fun x => hEq.symm ▸ hDeg x)
    (fun {_ _ _ _} h k => InternalSparse.tag_unique S (incidence_cycleFree G) h.ne
      (S.supported h).1 (S.supported h).2 (S.supported k).1 (S.supported k).2) hNZ
  refine ⟨PacketExit.Padded (fillers T),PacketEncode.graph T,hs.1,hs.2.1,hs.2.2,?_⟩
  intro W H f hf hv
  obtain ⟨e,hO,hDist,hVal,hStar⟩ := connected_packet_embedding num hNZ f hf hv
    (incidence_cycleFree G) (piece_nonseparable G) hCount hSC
  exact ⟨_,e,hO,hDist,hVal,hStar⟩

#print axioms induced_countable_blocks
#print axioms tag_card_le
#print axioms encodeComponent

def BlockEmb (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ e : G ↪g H, PreservesEDist G H e ∧ PreservesValency G H e ∧
    (∀ x, valency G x ≤ ℵ₀ → FillsStar G H e x) ∧
    (∀ K, IsMaximalBlock G K → IsMaximalBlock H (K.map e.toEmbedding))

theorem iso_map_eq_comap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (K : SimpleGraph V) : K.map e.toEquiv.toEmbedding = K.comap e.symm := by
  ext x y
  rw [map_adj]
  constructor
  · rintro ⟨z,w,h,hx,hy⟩
    change e z = x at hx
    change e w = y at hy
    subst x
    subst y
    change K.Adj (e.symm (e z)) (e.symm (e w))
    simpa only [RelIso.symm_apply_apply] using h
  · intro h
    exact ⟨e.symm x,e.symm y,h,e.apply_symm_apply x,e.apply_symm_apply y⟩

theorem iso_map_max {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {K : SimpleGraph V} (h : IsMaximalBlock G K) : IsMaximalBlock H (K.map e.toEquiv.toEmbedding) := by
  rw [iso_map_eq_comap]
  exact InternalSparse.SparseConnector.maximalBlock_comap_of_support_range e.symm.toEmbedding
    (fun x _ => ⟨e x,e.symm_apply_apply x⟩) h

theorem support_map_card {K : SimpleGraph V} (f : V ↪ W) :
    Cardinal.mk (K.map f).support = Cardinal.mk K.support := by
  rw [SimpleGraph.support_map]
  exact Cardinal.mk_image_eq f.injective

theorem countable_blocks_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : HasCountableBlocks G) : HasCountableBlocks H := by
  intro K hK
  have hm := iso_map_max e.symm hK
  have hc := h _ hm
  rwa [support_map_card] at hc

theorem map_comp_eq {U : Type u} (K : SimpleGraph V) (f : V ↪ W) (g : W ↪ U) :
    (K.map f).map g = K.map (f.trans g) := by
  ext x y
  rw [map_adj,map_adj]
  constructor
  · rintro ⟨a,b,hab,rfl,rfl⟩
    obtain ⟨c,d,hcd,rfl,rfl⟩ := (map_adj f _ _ _).mp hab
    exact ⟨c,d,hcd,rfl,rfl⟩
  · rintro ⟨a,b,hab,rfl,rfl⟩
    exact ⟨f a,f b,(map_adj f _ _ _).mpr ⟨a,b,hab,rfl,rfl⟩,rfl,rfl⟩

theorem iso_whole_star {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x : V) :
    FillsStar G H e x := by
  exact e.image_neighborSet

theorem blockEmb_transport {U T : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph U} {H' : SimpleGraph T} (a : G' ≃g G) (b : H ≃g H')
    (h : BlockEmb G H) : BlockEmb G' H' := by
  obtain ⟨e,hd,hv,hs,hb⟩ := h
  let f := b.toEmbedding.comp (e.comp a.toEmbedding)
  refine ⟨f,fun x y => (preservesEDist_of_iso b _ _).trans
    ((hd _ _).trans (preservesEDist_of_iso a x y)),fun x =>
      (valency_iso a x).trans ((hv (a x)).trans (valency_iso b _)),?_,?_⟩
  · intro x hx
    have ha := hs (a x) ((valency_iso a x).symm.trans_le hx)
    change ((fun y => b (e (a y))) '' G'.neighborSet x) = H'.neighborSet (b (e (a x)))
    rw [show ((fun y => b (e (a y))) '' G'.neighborSet x) =
      b '' (e '' (a '' G'.neighborSet x)) by simp only [Set.image_image]]
    rw [iso_whole_star a x,ha,iso_whole_star b _]
  · intro K hK
    have ha := iso_map_max a hK
    have hT := iso_map_max b (hb _ ha)
    rw [map_comp_eq,map_comp_eq] at hT
    exact hT

theorem blockEmb_of_system_map {BA BB : Type u} {S : System V BA} {T : System W BB}
    (e : S.Map T) (ho : OntoMembers e)
    (hd : PreservesEDist S.graph T.graph e.point)
    (hv : PreservesValency S.graph T.graph e.point)
    (hs : ∀ x, valency S.graph x ≤ ℵ₀ → FillsStar S.graph T.graph e.point x)
    (hS : CycleFree S.incidence) (hSN : ∀ b, Nonseparable (S.piece b))
    (hT : CycleFree T.incidence) (hTN : ∀ b, Nonseparable (T.piece b)) :
    BlockEmb S.graph T.graph := by
  let f : S.graph ↪g T.graph :=
    ⟨e.point,by intro x y; rw [← edist_eq_one_iff_adj,← edist_eq_one_iff_adj,hd x y]⟩
  refine ⟨f,hd,hv,hs,?_⟩
  intro K hK
  obtain ⟨b,rfl,_⟩ := (InternalSparse.maximal_iff_system_piece S hS hSN K).mp hK
  change IsMaximalBlock T.graph ((S.piece b).map e.point)
  rw [onto_piece_exact e ho]
  exact InternalSparse.nonseparable_piece_maximal T hT (e.tag b) (hTN _)

theorem countable_of_system {BA : Type u} (S : System V BA)
    (hc : CycleFree S.incidence) (hn : ∀ b, Nonseparable (S.piece b))
    (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀) : HasCountableBlocks S.graph := by
  intro G hg
  obtain ⟨b,rfl,_⟩ := (InternalSparse.maximal_iff_system_piece S hc hn G).mp hg
  exact (Cardinal.mk_le_mk_of_subset (fun x hx => by
    obtain ⟨y,hy⟩ := hx
    exact (S.supported hy).1)).trans (hCnt b)

theorem countable_blocks_of_forest {G : SimpleGraph V} (h : CycleFree G) : HasCountableBlocks G := by
  classical
  intro K hK
  obtain ⟨b,rfl⟩ := (OrdinaryBlocks.maximal_iff_piece G K).mp hK
  obtain ⟨e,rfl⟩ := tag_representative G b
  have hB : G.IsBridge e.val := (SimpleGraph.isBridge_iff_forall_cycle_notMem e.property).mpr
    (fun _ p hp => (h p hp).elim)
  rw [← show (OrdinaryBlocks.system G).members (tag G e) = (piece G (tag G e)).support from rfl]
  rw [bridge_members_eq_endpoints G e hB]
  have hFin (a : Sym2 V) : {x | x ∈ a}.Finite := by
    induction a using Sym2.inductionOn with
    | hf a b =>
      have he : {x | x ∈ s(a,b)} = ({a,b} : Set V) := by ext x; simp [Sym2.mem_iff]
      rw [he]
      exact (Set.finite_singleton _).insert _
  exact Cardinal.mk_le_aleph0_iff.mpr (hFin e.val).countable

#print axioms blockEmb_transport
#print axioms blockEmb_of_system_map
#print axioms countable_of_system
#print axioms countable_blocks_of_forest

theorem pool_acyclic {I : Type u} {X B : I → Type u} (S : ∀ i, System (X i) (B i))
    (h : ∀ i, CycleFree (S i).incidence) : CycleFree (pool S).incidence :=
  induced_cycleFree (sigma_cycleFree _ h) (incidenceIso S).toEmbedding

theorem sigma_card_le {I : Type u} {X : I → Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) (hX : ∀ i, Cardinal.mk (X i) ≤ κ) :
    Cardinal.mk (Σ i,X i) ≤ κ := by
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ _ hX).trans
    (by rw [Cardinal.sum_const']; exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self hκ))

theorem sigma_whole_star {I J : Type u} {X : I → Type u} {Y : J → Type u}
    {A : ∀ i, SimpleGraph (X i)} {B : ∀ j, SimpleGraph (Y j)}
    (m : I ↪ J) (e : ∀ i, A i ↪g B (m i)) (i : I) (x : X i)
    (h : FillsStar (A i) (B (m i)) (e i) x) :
    FillsStar (sigmaGraph A) (sigmaGraph B) (sigmaEmbedding m e) ⟨i,x⟩ := by
  have hA := sigmaGraphIn_star A i x
  have hB := sigmaGraphIn_star B (m i) (e i x)
  change ((fun y : Σ i,X i => ⟨m y.1,e y.1 y.2⟩) '' (sigmaGraph A).neighborSet ⟨i,x⟩) =
    (sigmaGraph B).neighborSet ⟨m i,e i x⟩
  have hA' : (Sigma.mk i) '' (A i).neighborSet x = (sigmaGraph A).neighborSet ⟨i,x⟩ := hA
  have hB' : (Sigma.mk (m i)) '' (B (m i)).neighborSet (e i x) = (sigmaGraph B).neighborSet ⟨m i,e i x⟩ := hB
  rw [← hA',← hB',Set.image_image,← h,Set.image_image]

theorem pooledBlockEmb {I J : Type u} {X B : I → Type u} {Y C : J → Type u}
    (S : ∀ i, System (X i) (B i)) (T : ∀ j, System (Y j) (C j))
    (m : I ↪ J) (e : ∀ i, (S i).Map (T (m i)))
    (hS : ∀ i, CycleFree (S i).incidence) (hSN : ∀ i b, Nonseparable ((S i).piece b))
    (hT : ∀ j, CycleFree (T j).incidence) (hTN : ∀ j b, Nonseparable ((T j).piece b))
    (hO : ∀ i, OntoMembers (e i))
    (hD : ∀ i, PreservesEDist (S i).graph (T (m i)).graph (e i).point)
    (hV : ∀ i, PreservesValency (S i).graph (T (m i)).graph (e i).point)
    (hStar : ∀ i x, valency (S i).graph x ≤ ℵ₀ → FillsStar (S i).graph (T (m i)).graph (e i).point x) :
    BlockEmb (pool S).graph (pool T).graph := by
  let F (i : I) : (S i).graph ↪g (T (m i)).graph :=
    ⟨(e i).point,by intro x y; rw [← edist_eq_one_iff_adj,← edist_eq_one_iff_adj,hD i x y]⟩
  let E := pooledMap m e
  refine blockEmb_of_system_map E (pooledMap_onto m e hO) ?_ ?_ ?_
    (pool_acyclic S hS) (pool_nonsep S hSN) (pool_acyclic T hT) (pool_nonsep T hTN)
  · rw [pool_graph,pool_graph]
    exact sigmaEmbedding_isometry (A := fun i => (S i).graph) (B := fun j => (T j).graph) m F hD
  · rw [pool_graph,pool_graph]
    exact sigmaEmbedding_valency (A := fun i => (S i).graph) (B := fun j => (T j).graph) m F hV
  · rw [pool_graph,pool_graph]
    rintro ⟨i,x⟩ hx
    exact sigma_whole_star (A := fun i => (S i).graph) (B := fun j => (T j).graph)
      m F i x (hStar i x ((sigmaGraphIn_valency (fun i => (S i).graph) i x).trans_le hx))

abbrev BlockCode (κ : Cardinal.{u}) := {G : CappedGraph κ // HasCountableBlocks G.val.graph}

def BlockCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : BlockCode κ) => BlockEmb G.val.val.graph H.val.val.graph) q

abbrev ReceiverIndex (κ : Cardinal.{u}) (W : Type u) := κ.out × W

def allReceiver (κ : Cardinal.{u}) (H : SimpleGraph W) :
    System (Σ i : ReceiverIndex κ W, (receiverGraft H i.2).Points)
      (Σ i : ReceiverIndex κ W, Σ a : Address H i.2, (present H a).B) :=
  pool (fun i : ReceiverIndex κ W => (receiverGraft H i.2).gluedSystem)

theorem recvIndex_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ) :
    Cardinal.mk (ReceiverIndex κ W) ≤ κ := by
  rw [Cardinal.mk_prod]
  simp only [Cardinal.mk_out,Cardinal.lift_id]
  exact (mul_le_mul' le_rfl hW).trans_eq (Cardinal.mul_eq_self hκ)

theorem allReceiver_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ)
    (H : SimpleGraph W) :
    Cardinal.mk (Σ i : ReceiverIndex κ W, (receiverGraft H i.2).Points) ≤ κ :=
  sigma_card_le hκ (recvIndex_le hκ hW) (fun i => receiver_size H hκ hW i.2)

theorem allReceiver_countable (κ : Cardinal.{u}) (H : SimpleGraph W) :
    HasCountableBlocks (allReceiver κ H).graph :=
  countable_of_system _ (pool_acyclic _ (fun i => receiver_acyclic H i.2))
    (pool_nonsep _ (fun i => receiver_nonseparable H i.2))
    (pool_countable _ (fun i => receiver_countable_pieces H i.2))

theorem allReceiver_cap {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (H : SimpleGraph W)
    (hd : ∀ x, valency H x < κ) : ∀ x, valency (allReceiver κ H).graph x < κ := by
  intro x
  unfold allReceiver
  rw [pool_graph]
  rcases x with ⟨i,x⟩
  exact (sigmaGraphIn_valency (fun j : ReceiverIndex κ W => (receiverGraft H j.2).gluedSystem.graph) i x).symm.trans_lt
    (receiver_strict_cap H i.2 hκ hd x)

def decoded {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (H : ForestCode κ) : BlockCode κ :=
  let G := H.val.val.graph
  let K := (allReceiver κ G).graph
  let hk := allReceiver_size hκ.le H.val.val.cardVertsLe G
  let e := GraphCode.normalIso K hk
  ⟨⟨GraphCode.ofGraph K hk,fun x => (valency_iso e.symm x).trans_lt
    (allReceiver_cap hκ G H.val.property _)⟩,countable_blocks_iso e (allReceiver_countable κ G)⟩

section Guest
variable {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (F : BlockCode κ)
abbrev OG := F.val.val.graph
abbrev Comp := (OG F).ConnectedComponent
def componentPart (i : Comp F) : EncodedComponent κ i.toSimpleGraph :=
  encodeComponent hκ i.toSimpleGraph i.connected_toSimpleGraph
    (induced_countable_blocks F.property i.supp)
    ((Cardinal.mk_subtype_le _).trans F.val.val.cardVertsLe)
    (fun x => (Cardinal.mk_le_of_injective
      ((Embedding.induce i.supp : i.toSimpleGraph ↪g OG F).mapNeighborSet x).injective).trans_lt
      (F.val.property x.val))

def allPartsGraph : SimpleGraph (Σ i : Comp F,(componentPart hκ F i).verts) :=
  sigmaGraph (fun i => (componentPart hκ F i).graph)

theorem partSize : Cardinal.mk (Σ i : Comp F,(componentPart hκ F i).verts) ≤ κ :=
  sigma_card_le hκ.le ((component_size (OG F)).trans F.val.val.cardVertsLe)
    (fun i => (componentPart hκ F i).size)

def encoded : ForestCode κ :=
  let K := allPartsGraph hκ F
  let hk := partSize hκ F
  let e := GraphCode.normalIso K hk
  ⟨⟨GraphCode.ofGraph K hk,fun x => (valency_iso e.symm x).trans_lt (by
    rcases e.symm x with ⟨i,v⟩
    exact (sigmaGraphIn_valency (fun j : Comp F => (componentPart hκ F j).graph) i v).symm.trans_lt
      ((componentPart hκ F i).strict v))⟩,
    induced_cycleFree (sigma_cycleFree _ (fun i => (componentPart hκ F i).acyclic)) e.symm.toEmbedding⟩

theorem decode_image (H : ForestCode κ)
    (e : (encoded hκ F).val.val.graph ↪g H.val.val.graph)
    (hv : PreservesValency (encoded hκ F).val.val.graph H.val.val.graph e) :
    BlockEmb F.val.val.graph (decoded hκ H).val.val.graph := by
  let G := H.val.val.graph
  let K := allPartsGraph hκ F
  let he : K ≃g (encoded hκ F).val.val.graph :=
    GraphCode.normalIso K (partSize hκ F)
  let A (i : Comp F) := OrdinaryBlocks.system i.toSimpleGraph
  let g (i : Comp F) : (componentPart hκ F i).graph ↪g G :=
    e.comp (he.toEmbedding.comp (sigmaGraphIn (fun i => (componentPart hκ F i).graph) i))
  have hg (i : Comp F) : PreservesValency (componentPart hκ F i).graph G (g i) :=
    fun x => (sigmaGraphIn_valency _ i x).trans ((valency_iso he _).trans (hv _))
  choose r f hO hDist hVal hStar using fun (i : Comp F) =>
    (componentPart hκ F i).reads G (g i).toHom (g i).injective (hg i)
  let idx : Comp F ↪ κ.out := Classical.choice ((Cardinal.le_def _ _).mp
    (((component_size (OG F)).trans F.val.val.cardVertsLe).trans_eq (Cardinal.mk_out _).symm))
  let m : Comp F ↪ ReceiverIndex κ H.val.val.verts :=
    ⟨fun i => (idx i,r i),fun _ _ h => idx.injective (congrArg Prod.fst h)⟩
  let T (j : ReceiverIndex κ H.val.val.verts) := (receiverGraft G j.2).gluedSystem
  have hBlock : BlockEmb (pool A).graph (allReceiver κ G).graph := by
    exact pooledBlockEmb A T m f (fun i => incidence_cycleFree i.toSimpleGraph)
      (fun i => piece_nonseparable i.toSimpleGraph) (fun j => receiver_acyclic G j.2)
      (fun j => receiver_nonseparable G j.2) hO hDist hVal hStar
  have hEq : (pool A).graph = sigmaGraph (fun i : Comp F => i.toSimpleGraph) := by
    rw [pool_graph]
    congr 1
    exact funext fun i => system_graph i.toSimpleGraph
  have hComp : F.val.val.graph ≃g (pool A).graph := hEq ▸ componentIso F.val.val.graph
  let normR := GraphCode.normalIso (allReceiver κ G).graph
    (allReceiver_size hκ.le H.val.val.cardVertsLe G)
  exact blockEmb_transport hComp normR hBlock

end Guest

theorem countable_block_cover_iff {κ q : Cardinal.{u}} (hκ : κ.IsSingular) :
    ForestCover κ q ↔ BlockCover κ q := by
  have hlt : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ))
  constructor
  · intro h
    refine cofinalAt_of_coding (encoded hlt) (decoded hlt) ?_ q h
    intro x y he
    obtain ⟨e,hv,_⟩ := he
    exact decode_image hlt x y e hv
  · intro h
    apply (uni_val_unroll_weak_tree_clause hκ).mpr
    let code (G : TreeCode κ) : BlockCode κ :=
      ⟨G.val.val,countable_blocks_of_forest G.val.property⟩
    exact cofinalAt_of_coding code (fun H : BlockCode κ => H.val.val)
      (fun _ _ ⟨e,_,hv,_,_⟩ => ⟨e.toHom,e.injective,hv⟩) q h

/-- Invariants and Universality 17.4.1, both exact comparisons at every
singular cardinal and at each possible cardinal budget. -/
theorem uni_val_unroll (κ q : Cardinal.{u}) (hκ : κ.IsSingular) :
    (ForestCover κ q ↔ WeakTreeCover κ q) ∧ (ForestCover κ q ↔ BlockCover κ q) :=
  ⟨uni_val_unroll_weak_tree_clause hκ,countable_block_cover_iff hκ⟩

#print axioms decode_image
#print axioms countable_block_cover_iff
#print axioms uni_val_unroll

end
end IU.Root.BlockIncidence.PacketTheorem
