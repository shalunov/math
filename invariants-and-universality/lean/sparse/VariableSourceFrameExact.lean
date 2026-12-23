module
public import ActualVariableCutExact
public import OpenPacketExtractionExact
public import PacketGraftExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.VariableSourceFrame
open PacketCut PacketGraft MenuCut VariablePacketCut ActualVariableCut
noncomputable section
variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
variable (b₀ : Cardinal.{u}) (hFree : CycleFree S.incidence)

abbrev kset := Key S root hConn b₀
abbrev state := cutCell S root hConn b₀

def key (p : V ⊕ B) : kset S root hConn b₀ :=
  ⟨(state S root hConn b₀ p).head,congrArg Cell.head
      (cell_head_fixed (orient S root hConn) (weightRule S root hConn b₀) p)⟩

theorem head_state (p : V ⊕ B) :
    state S root hConn b₀ (key S root hConn b₀ p).val = state S root hConn b₀ p :=
  cell_head_fixed (orient S root hConn) (weightRule S root hConn b₀) p

theorem key_eq_of_cell_eq {x y : V ⊕ B}
    (h : state S root hConn b₀ x = state S root hConn b₀ y) :
    key S root hConn b₀ x = key S root hConn b₀ y :=
  Subtype.ext (congrArg Cell.head h)

abbrev rootTest (i : kset S root hConn b₀) := i.val = Sum.inl root

def External (i : kset S root hConn b₀) (x : V) : Prop :=
  (orient S root hConn).R (.inl x) i.val

theorem external_unique {i : kset S root hConn b₀} {x y : V}
    (hx : External S root hConn b₀ i x) (hy : External S root hConn b₀ i y) : x = y :=
  Sum.inl.inj ((orient S root hConn).unique hx hy)

theorem external_not_owned {i : kset S root hConn b₀} {x : V}
    (h : External S root hConn b₀ i x) : key S root hConn b₀ (.inl x) ≠ i := by
  intro he
  have hh := reaches_cell_head (orient S root hConn) (weightRule S root hConn b₀) (.inl x)
  have hr := kept_rank (orient S root hConn) (weightRule S root hConn b₀) hh
  change (orient S root hConn).rank (key S root hConn b₀ (.inl x)).val ≤ _ at hr
  rw [he] at hr
  exact ((orient S root hConn).raises h).not_ge hr

def Points (i : kset S root hConn b₀) : Set V :=
  {x | key S root hConn b₀ (.inl x) = i ∨ External S root hConn b₀ i x}

def Tags (i : kset S root hConn b₀) : Set B :=
  {t | key S root hConn b₀ (.inr t) = i}

include hFree in
theorem actual_block_in_own_packet {t : B} {x : V} (h : x ∈ S.members t) :
    x ∈ Points S root hConn b₀ (key S root hConn b₀ (.inr t)) := by
  have hAdj := S.pointPiece h
  rcases full_root_edge_direction S.incidence (.inl root) hConn hFree hAdj with hp|hp
  · have hs := cell_child (orient S root hConn) (weightRule S root hConn b₀) hp
    cases hC : (weightRule S root hConn b₀).switch (.inl x)
        (state S root hConn b₀ (.inl x)).scale with
    | none =>
      rw [hC] at hs
      exact Or.inl (key_eq_of_cell_eq S root hConn b₀ hs.symm)
    | some d =>
      rw [hC] at hs
      have he : (key S root hConn b₀ (.inr t)).val = .inr t :=
        congrArg Cell.head hs
      apply Or.inr
      unfold External
      rwa [he]
  · have hs := cell_child (orient S root hConn) (weightRule S root hConn b₀) hp
    exact Or.inl (key_eq_of_cell_eq S root hConn b₀ hs)

def packetSys (i : kset S root hConn b₀) :
    System (Points S root hConn b₀ i) (Tags S root hConn b₀ i) where
  members t := {x | x.val ∈ S.members t.val}
  piece t := (S.piece t.val).induce _
  supported h := S.supported h

def Packed (i : kset S root hConn b₀) {p : V} (h : External S root hConn b₀ i p) :
    Points S root hConn b₀ i := ⟨p,Or.inr h⟩

def slot (i : kset S root hConn b₀) : Option (Points S root hConn b₀ i) :=
  if h : ∃ p, External S root hConn b₀ i p then some (Packed S root hConn b₀ i h.choose_spec) else none

theorem slot_iff (i : kset S root hConn b₀) (x : Points S root hConn b₀ i) :
    slot S root hConn b₀ i = some x ↔ External S root hConn b₀ i x.val := by
  unfold slot
  by_cases he : ∃ p, External S root hConn b₀ i p
  · rw [dite_eq_left he]
    exact ⟨fun h => (congrArg Subtype.val (Option.some.inj h)) ▸ he.choose_spec,
      fun h => congrArg some (Subtype.ext (external_unique S root hConn b₀ he.choose_spec h))⟩
  · rw [dite_eq_right he]
    constructor
    · intro heq
      cases heq
    · intro hx
      exact (he ⟨_,hx⟩).elim

theorem owns_iff (i : kset S root hConn b₀) (x : Points S root hConn b₀ i) :
    some x ≠ slot S root hConn b₀ i ↔ key S root hConn b₀ (.inl x.val) = i := by
  constructor
  · intro h
    exact x.property.resolve_right (fun he => h (((slot_iff S root hConn b₀ i x).mpr he).symm))
  · intro h he
    exact external_not_owned S root hConn b₀ ((slot_iff S root hConn b₀ i x).mp he.symm) h

def owner (x : V) :
    Σ i : kset S root hConn b₀, {p : Points S root hConn b₀ i // some p ≠ slot S root hConn b₀ i} :=
  let i := key S root hConn b₀ (.inl x)
  ⟨i,⟨⟨x,Or.inl rfl⟩,(owns_iff S root hConn b₀ i _).mpr rfl⟩⟩

def up (i : kset S root hConn b₀) :
    Option (Σ j : kset S root hConn b₀, {x : Points S root hConn b₀ j // some x ≠ slot S root hConn b₀ j}) :=
  if h : ∃ p, External S root hConn b₀ i p then some (owner S root hConn b₀ h.choose) else none

theorem up_pick {i : kset S root hConn b₀} {x : V} (h : External S root hConn b₀ i x) :
    up S root hConn b₀ i = some (owner S root hConn b₀ x) := by
  have he : ∃ p, External S root hConn b₀ i p := ⟨x,h⟩
  rw [up,dite_eq_left he,external_unique S root hConn b₀ he.choose_spec h]

theorem up_external {i : kset S root hConn b₀}
    {p : Σ j : kset S root hConn b₀, {x : Points S root hConn b₀ j // some x ≠ slot S root hConn b₀ j}}
    (h : up S root hConn b₀ i = some p) : External S root hConn b₀ i p.2.val.val := by
  unfold up at h
  split at h
  · rename_i hx
    have he := (Option.some.inj h).symm
    subst p
    exact hx.choose_spec
  · cases h

theorem parent_owner_rank {i : kset S root hConn b₀} {x : V}
    (h : External S root hConn b₀ i x) :
    (orient S root hConn).rank (key S root hConn b₀ (.inl x)).val <
      (orient S root hConn).rank i.val := by
  have hR := reaches_cell_head (orient S root hConn) (weightRule S root hConn b₀) (.inl x)
  exact (kept_rank (orient S root hConn) (weightRule S root hConn b₀) hR).trans_lt
    ((orient S root hConn).raises h)

def frame : Graft (kset S root hConn b₀) (fun i => Points S root hConn b₀ i)
    (fun i => Tags S root hConn b₀ i) where
  localSys i := packetSys S root hConn b₀ i
  port := slot S root hConn b₀
  index i := (orient S root hConn).rank i.val
  up := up S root hConn b₀
  proper := by
    intro i j x he
    have h := parent_owner_rank S root hConn b₀ (up_external S root hConn b₀ he)
    rw [(owns_iff S root hConn b₀ j x.val).mp x.property] at h
    exact h
  port_iff := by
    intro i
    unfold slot up
    split <;> rfl

#print axioms actual_block_in_own_packet
#print axioms frame

def pointEquiv : (frame S root hConn b₀).Points ≃ V where
  toFun x := x.2.val.val
  invFun := owner S root hConn b₀
  left_inv := by
    rintro ⟨i,x⟩
    have h := (owns_iff S root hConn b₀ i x.val).mp x.property
    rcases x with ⟨⟨y,hy⟩,hx⟩
    change key S root hConn b₀ (.inl y) = i at h
    subst i
    rfl
  right_inv := fun _ => rfl

def tagEquiv : Graft.Tags (B := fun i => Tags S root hConn b₀ i) ≃ B where
  toFun x := x.2.val
  invFun t := ⟨key S root hConn b₀ (.inr t),⟨t,rfl⟩⟩
  left_inv := by
    rintro ⟨i,⟨t,h⟩⟩
    change key S root hConn b₀ (.inr t) = i at h
    subst i
    rfl
  right_inv := fun _ => rfl

theorem point_readback (i : kset S root hConn b₀) (x : Points S root hConn b₀ i) :
    pointEquiv S root hConn b₀ ((frame S root hConn b₀).pointIn i x) = x.val := by
  by_cases hx : some x = slot S root hConn b₀ i
  · have hExt := (slot_iff S root hConn b₀ i x).mp hx.symm
    have hh := up_pick S root hConn b₀ hExt
    have he := (frame S root hConn b₀).point_external hx
    have hh' : (frame S root hConn b₀).pointIn i x = owner S root hConn b₀ x.val :=
      Option.some.inj (he.symm.trans hh)
    rw [hh']
    rfl
  · rw [show (frame S root hConn b₀).pointIn i x = ⟨i,⟨x,hx⟩⟩ from
      (frame S root hConn b₀).point_owned ⟨x,hx⟩]
    rfl

def systemMap (hFree : CycleFree S.incidence) :
    S.Map (frame S root hConn b₀).gluedSystem where
  point := (pointEquiv S root hConn b₀).symm.toEmbedding
  tag := (tagEquiv S root hConn b₀).symm.toEmbedding
  mapMem := by
    intro t x hx
    let i := key S root hConn b₀ (.inr t)
    let w : Points S root hConn b₀ i := ⟨x,actual_block_in_own_packet S root hConn b₀ hFree hx⟩
    refine ⟨w,hx,?_⟩
    apply (pointEquiv S root hConn b₀).injective
    exact point_readback S root hConn b₀ i w
  mapEdge := by
    intro t x y h
    let i := key S root hConn b₀ (.inr t)
    let u : Points S root hConn b₀ i := ⟨x,actual_block_in_own_packet S root hConn b₀ hFree (S.supported h).1⟩
    let v : Points S root hConn b₀ i := ⟨y,actual_block_in_own_packet S root hConn b₀ hFree (S.supported h).2⟩
    have he (z : Points S root hConn b₀ i) :
        (frame S root hConn b₀).pointIn i z = owner S root hConn b₀ z.val := by
      apply (pointEquiv S root hConn b₀).injective
      exact point_readback S root hConn b₀ i z
    change ((frame S root hConn b₀).gluedSystem.piece ⟨i,⟨t,rfl⟩⟩).Adj
        (owner S root hConn b₀ x) (owner S root hConn b₀ y)
    rw [← he u,← he v]
    exact ((frame S root hConn b₀).glued_local_edges_exact i ⟨t,rfl⟩ u v).mpr h
  reflectEdge := by
    intro t x y _ _ h
    let i := key S root hConn b₀ (.inr t)
    change (((packetSys S root hConn b₀ i).piece ⟨t,rfl⟩).map
      ((frame S root hConn b₀).pointIn i)).Adj (owner S root hConn b₀ x) (owner S root hConn b₀ y) at h
    obtain ⟨u,v,h,hu,hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    have hU : u.val = x := (point_readback S root hConn b₀ i u).symm.trans
      (congrArg (pointEquiv S root hConn b₀) hu)
    have hV : v.val = y := (point_readback S root hConn b₀ i v).symm.trans
      (congrArg (pointEquiv S root hConn b₀) hv)
    change (S.piece t).Adj u.val v.val at h
    exact hU ▸ hV ▸ h

theorem source_whole_members :
    CountablePackets.OntoMembers (systemMap S root hConn b₀ hFree) := by
  intro t
  let i := key S root hConn b₀ (.inr t)
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z.val,hz,?_⟩
    apply (pointEquiv S root hConn b₀).injective
    exact (point_readback S root hConn b₀ i z).symm
  · rintro ⟨z,hz,rfl⟩
    exact (systemMap S root hConn b₀ hFree).mapMem hz

include hFree in
def exact_graph : S.graph ≃g (frame S root hConn b₀).gluedSystem.graph where
  toEquiv := (pointEquiv S root hConn b₀).symm
  map_rel_iff' := by
    let f := systemMap S root hConn b₀ hFree
    intro x y
    change (frame S root hConn b₀).gluedSystem.graph.Adj (f.point x) (f.point y) ↔ S.graph.Adj x y
    constructor
    · intro hh
      obtain ⟨t,ht⟩ := iSup_adj.mp hh
      let b := tagEquiv S root hConn b₀ t
      have he : f.tag b = t := (tagEquiv S root hConn b₀).symm_apply_apply t
      rw [← he] at ht
      exact iSup_adj.mpr ⟨b,f.reflectEdge
        (CountablePackets.onto_reflect_mem f (source_whole_members S root hConn b₀ hFree)
          ((frame S root hConn b₀).gluedSystem.supported ht).1)
        (CountablePackets.onto_reflect_mem f (source_whole_members S root hConn b₀ hFree)
          ((frame S root hConn b₀).gluedSystem.supported ht).2) ht⟩
    · exact f.graphHom.map_adj

#print axioms point_readback
#print axioms source_whole_members
#print axioms exact_graph

end
end IU.Root.BlockIncidence.VariableSourceFrame
