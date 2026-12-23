module
public import MenuCutExact

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.MenuCut
open PacketCut PacketJoin CountablePackets
noncomputable section
variable {V B : Type u}

section OpenPiece
variable (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
  (b : Cardinal.{u}) (c : B) (parent : V)

def InCone (z : V ⊕ B) : Prop :=
  Relation.ReflTransGen (cutBelow S root hConn b).R (.inr c) z

def OpenPoints : Set V :=
  {x | InCone S root hConn b c (.inl x) ∨ x = parent}

def OpenTags : Set B := {i | InCone S root hConn b c (.inr i)}

def openSystem : System (OpenPoints S root hConn b c parent) (OpenTags S root hConn b c) where
  members t := {x | x.val ∈ S.members t.val}
  piece t := (S.piece t.val).induce _
  supported h := S.supported h

variable (hParent : (FullOrientation S root hConn).R (.inl parent) (.inr c))
variable (hFree : CycleFree S.incidence)

theorem cut_path_rank {x y : V ⊕ B}
    (h : Relation.ReflTransGen (cutBelow S root hConn b).R x y) :
    (FullOrientation S root hConn).rank x ≤ (FullOrientation S root hConn).rank y := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih =>
    exact ih.trans ((FullOrientation S root hConn).raises ⟨trivial,he.2⟩).le

include hParent in
theorem external_not_in_cone : ¬InCone S root hConn b c (.inl parent) := by
  intro h
  exact ((FullOrientation S root hConn).raises hParent).not_ge (cut_path_rank S root hConn b h)

include hParent hFree in
theorem external_tag_unique {t : OpenTags S root hConn b c} (h : parent ∈ S.members t.val) :
    t.val = c := by
  have hx := S.pointPiece h
  have ht : InCone S root hConn b c (.inr t.val) := t.property
  rcases full_root_edge_direction S.incidence (.inl root) hConn hFree hx with g|g
  · change Relation.ReflTransGen (cutBelow S root hConn b).R (.inr c) (.inr t.val) at ht
    rcases Relation.ReflTransGen.cases_tail ht with he|⟨z,hp,he⟩
    · exact Sum.inr.inj he
    · have hEq : z = .inl parent := (FullOrientation S root hConn).unique ⟨trivial,he.2⟩ g
      subst z
      exact (external_not_in_cone S root hConn b c parent hParent hp).elim
  · have htRank := cut_path_rank S root hConn b ht
    have hp := (FullOrientation S root hConn).raises hParent
    have hg := (FullOrientation S root hConn).raises g
    exact (lt_irrefl _ ((hp.trans_le htRank).trans hg)).elim

include hParent hFree in
theorem actual_members_in_open {t : OpenTags S root hConn b c} {x : V}
    (h : x ∈ S.members t.val) : x ∈ OpenPoints S root hConn b c parent := by
  have hh := S.pointPiece h
  have ht : InCone S root hConn b c (.inr t.val) := t.property
  rcases full_root_edge_direction S.incidence (.inl root) hConn hFree hh with g|g
  · change Relation.ReflTransGen (cutBelow S root hConn b).R (.inr c) (.inr t.val) at ht
    rcases Relation.ReflTransGen.cases_tail ht with he|⟨z,hp,he⟩
    · have ht' : t.val = c := Sum.inr.inj he
      rw [ht'] at g
      exact Or.inr (Sum.inl.inj ((FullOrientation S root hConn).unique g hParent))
    · have hEq : z = .inl x := (FullOrientation S root hConn).unique ⟨trivial,he.2⟩ g
      subst z
      exact Or.inl hp
  · exact Or.inl (ht.tail ⟨trivial,g.2⟩)

def cone_incidence_subgraph :
    (openSystem S root hConn b c parent).incidence ↪g S.incidence := by
  refine ⟨⟨Sum.map Subtype.val Subtype.val,?_⟩,?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  · rintro (x|x) (y|y) <;> rfl

include hFree in
theorem open_incidence_acyclic :
    CycleFree (openSystem S root hConn b c parent).incidence := by
  let f := cone_incidence_subgraph S root hConn b c parent
  exact fun _ w hw => hFree (w.map f.toHom) (hw.map f.injective)

include hParent hFree in
theorem open_whole_pieces (h : ∀ t, OrdinaryBlocks.Nonseparable (S.piece t)) :
    ∀ t, OrdinaryBlocks.Nonseparable ((openSystem S root hConn b c parent).piece t) := by
  intro t
  refine InternalSparse.SparseConnector.nonseparable_induce_of_support_subset
    (fun x hx => ?_) (h t.val)
  obtain ⟨y,hy⟩ := hx
  exact actual_members_in_open S root hConn b c parent hParent hFree (S.supported hy).1

include hParent in
theorem open_cone_preconnected :
    (openSystem S root hConn b c parent).incidence.Preconnected := by
  let U := openSystem S root hConn b c parent
  let C : OpenTags S root hConn b c := ⟨c,.refl⟩
  let introNode (u : V ⊕ B) (h : InCone S root hConn b c u) :
      OpenPoints S root hConn b c parent ⊕ OpenTags S root hConn b c :=
    match u with
    | .inl x => .inl ⟨x,Or.inl h⟩
    | .inr i => .inr ⟨i,h⟩
  have hr (z : V ⊕ B) (h : InCone S root hConn b c z) :
      U.incidence.Reachable (.inr C) (introNode z h) := by
    induction h with
    | refl => exact Reachable.refl _
    | @tail y z p hEdge ih =>
      have hAdj := actual_wrapper_adj S.incidence (.inl root) hConn hEdge
      change U.incidence.Reachable (.inr C) (introNode z (p.tail hEdge))
      have he : U.incidence.Adj (introNode y p) (introNode z (p.tail hEdge)) := by
        rcases y with (x|x) <;> rcases z with (z|z) <;> exact hAdj
      exact ih.trans he.reachable
  have reach (z : OpenPoints S root hConn b c parent ⊕ OpenTags S root hConn b c) :
      U.incidence.Reachable (.inr C) z := by
    rcases z with (⟨x,h|h⟩|⟨i,h⟩)
    · exact hr (.inl x) h
    · subst x
      exact (show U.incidence.Adj (.inr C) (.inl ⟨parent,Or.inr rfl⟩) from
        (actual_wrapper_adj S.incidence (.inl root) hConn hParent).symm).reachable
    · exact hr (.inr i) h
  exact fun x y => (reach x).symm.trans (reach y)

theorem open_sizes (hb : ℵ₀ ≤ b)
    (h : Cardinal.mk {z | InCone S root hConn b c z} ≤ b) :
    Cardinal.mk (OpenPoints S root hConn b c parent) ≤ b ∧
      Cardinal.mk (OpenTags S root hConn b c) ≤ b := by
  classical
  have hP : Cardinal.mk {x | InCone S root hConn b c (.inl x)} ≤ b := by
    let f (x : {x | InCone S root hConn b c (.inl x)}) : {z | InCone S root hConn b c z} :=
      ⟨.inl x.val,x.property⟩
    exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ hh =>
      Subtype.ext (Sum.inl.inj (congrArg Subtype.val hh)))).trans h
  constructor
  · have hEq : OpenPoints S root hConn b c parent =
        insert parent {x | InCone S root hConn b c (.inl x)} := by
      ext x
      change (InCone S root hConn b c (.inl x) ∨ x = parent) ↔ _
      simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,or_comm]
    rw [hEq]
    exact Cardinal.mk_insert_le.trans ((add_le_add hP (le_refl (1 : Cardinal.{u}))).trans
      (Cardinal.add_eq_left hb ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hb)).le)
  · let f (x : OpenTags S root hConn b c) : {z | InCone S root hConn b c z} :=
      ⟨.inr x.val,x.property⟩
    exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ hh =>
      Subtype.ext (Sum.inr.inj (congrArg Subtype.val hh)))).trans h

#print axioms external_tag_unique
#print axioms actual_members_in_open
#print axioms open_whole_pieces
#print axioms open_cone_preconnected
#print axioms open_sizes

end OpenPiece

section OpenStars
variable (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
  (b : Cardinal.{u}) (c : B) (parent : V)
variable (hParent : (FullOrientation S root hConn).R (.inl parent) (.inr c))
variable (hFree : CycleFree S.incidence)

theorem cone_point_predecessor {x : V} (h : InCone S root hConn b c (.inl x)) :
    ∃ t : OpenTags S root hConn b c, (FullOrientation S root hConn).R (.inr t.val) (.inl x) := by
  rcases Relation.ReflTransGen.cases_tail h with he|⟨z,hz,he⟩
  · cases he
  · rcases z with (y|t)
    · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn he).elim
    · exact ⟨⟨t,hz⟩,trivial,he.2⟩

include hFree in
theorem internal_stays_whole {x : V} (hx : InCone S root hConn b c (.inl x))
    (hLt : childWeight S root hConn x < b)
    {t : B} (ht : x ∈ S.members t) : t ∈ OpenTags S root hConn b c := by
  rcases full_root_edge_direction S.incidence (.inl root) hConn hFree (S.pointPiece ht) with h|h
  · exact hx.tail ⟨hLt,h.2⟩
  · obtain ⟨t',ht'⟩ := cone_point_predecessor S root hConn b c hx
    have he := Sum.inr.inj ((FullOrientation S root hConn).unique h ht')
    exact he.symm ▸ t'.property

include hParent hFree in
theorem exit_only_incoming {x : V} (hx : InCone S root hConn b c (.inl x))
    (hGe : b ≤ childWeight S root hConn x) (t : OpenTags S root hConn b c)
    (ht : x ∈ S.members t.val) : (FullOrientation S root hConn).R (.inr t.val) (.inl x) := by
  rcases full_root_edge_direction S.incidence (.inl root) hConn hFree (S.pointPiece ht) with h|h
  · rcases Relation.ReflTransGen.cases_tail t.property with he|⟨z,hz,he⟩
    · exact (external_not_in_cone S root hConn b c parent hParent
        ((Sum.inl.inj ((FullOrientation S root hConn).unique (he ▸ h) hParent)) ▸ hx)).elim
    · have hEq : z = .inl x := (FullOrientation S root hConn).unique ⟨trivial,he.2⟩ h
      subst z
      exact (hGe.not_gt he.1).elim
  · exact h

def openGraphMap : (openSystem S root hConn b c parent).graph →g S.graph where
  toFun := Subtype.val
  map_rel' := fun h => by
    obtain ⟨t,ht⟩ := iSup_adj.mp h
    exact iSup_adj.mpr ⟨t.val,ht⟩

include hParent hFree in
theorem internal_all_neighbors {x : V} (hx : InCone S root hConn b c (.inl x))
    (hLt : childWeight S root hConn x < b) :
    valency (openSystem S root hConn b c parent).graph ⟨x,Or.inl hx⟩ = valency S.graph x := by
  let U := (openSystem S root hConn b c parent).graph
  let xx : OpenPoints S root hConn b c parent := ⟨x,Or.inl hx⟩
  let f (y : U.neighborSet xx) : S.graph.neighborSet x :=
    ⟨y.val.val,(openGraphMap S root hConn b c parent).map_adj y.property⟩
  apply Cardinal.mk_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · rintro y z h
    exact Subtype.ext (Subtype.ext (congrArg (fun r : S.graph.neighborSet x => r.val) h))
  · rintro ⟨y,hy⟩
    obtain ⟨t,ht⟩ := iSup_adj.mp hy
    have hT := internal_stays_whole S root hConn b c hFree hx hLt (S.supported ht).1
    let yy : OpenPoints S root hConn b c parent :=
      ⟨y,actual_members_in_open S root hConn b c parent hParent hFree (t := ⟨t,hT⟩)
        (S.supported ht).2⟩
    have he : U.Adj xx yy := iSup_adj.mpr ⟨⟨t,hT⟩,ht⟩
    exact ⟨⟨yy,he⟩,rfl⟩

include hParent hFree in
theorem exit_degree_exact_incoming {x : V} (hx : InCone S root hConn b c (.inl x))
    (hGe : b ≤ childWeight S root hConn x) (t : OpenTags S root hConn b c)
    (ht : (FullOrientation S root hConn).R (.inr t.val) (.inl x)) :
    valency (openSystem S root hConn b c parent).graph ⟨x,Or.inl hx⟩ =
      valency (S.piece t.val) x := by
  let U := (openSystem S root hConn b c parent).graph
  let xx : OpenPoints S root hConn b c parent := ⟨x,Or.inl hx⟩
  let f (y : U.neighborSet xx) : (S.piece t.val).neighborSet x :=
    ⟨y.val.val,by
      obtain ⟨t',ht'⟩ := iSup_adj.mp y.property
      have hT := exit_only_incoming S root hConn b c parent hParent hFree hx hGe t' (S.supported ht').1
      have he : t'.val = t.val := Sum.inr.inj ((FullOrientation S root hConn).unique hT ht)
      exact he ▸ ht'⟩
  have hf (y : U.neighborSet xx) : (f y).val = y.val.val := rfl
  apply Cardinal.mk_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro y z he
    apply Subtype.ext
    apply Subtype.ext
    exact (hf y).symm.trans ((congrArg (fun q : (S.piece t.val).neighborSet x => q.val) he).trans (hf z))
  · intro y
    let z : OpenPoints S root hConn b c parent :=
      ⟨y.val,actual_members_in_open S root hConn b c parent hParent hFree (t := t)
        (S.supported y.property).2⟩
    let j : U.neighborSet xx := ⟨z,iSup_adj.mpr ⟨t,y.property⟩⟩
    exact ⟨j,Subtype.ext (hf j)⟩

include hParent hFree in
theorem exit_degree_lt_actual_weight (m : Cardinal.{u}) (hm : m < b) (hb : ℵ₀ ≤ b)
    (hStrict : ∀ t x, x ∈ S.members t → m < valency S.graph x →
      valency (S.piece t) x < valency S.graph x)
    {x : V} (hx : InCone S root hConn b c (.inl x))
    (hGe : b ≤ childWeight S root hConn x) :
    valency (openSystem S root hConn b c parent).graph ⟨x,Or.inl hx⟩ <
      childWeight S root hConn x := by
  have hq := child_weight_below_degree S root hConn (fun {_ _ _ _} h k =>
    InternalSparse.tag_unique S hFree h.ne (S.supported h).1 (S.supported h).2
      (S.supported k).1 (S.supported k).2) x
  have hd := high_infinite_child_weight S root hConn hFree m hStrict
    (hm.trans_le (hGe.trans hq)) (hb.trans (hGe.trans hq))
  obtain ⟨t,ht⟩ := cone_point_predecessor S root hConn b c hx
  rw [exit_degree_exact_incoming S root hConn b c parent hParent hFree hx hGe t ht,hd]
  exact hStrict t.val x (actual_wrapper_adj S.incidence (.inl root) hConn ht).symm
    (hm.trans_le (hGe.trans hq))

#print axioms internal_all_neighbors
#print axioms exit_degree_exact_incoming
#print axioms exit_degree_lt_actual_weight

end OpenStars

end
end IU.Root.BlockIncidence.MenuCut
