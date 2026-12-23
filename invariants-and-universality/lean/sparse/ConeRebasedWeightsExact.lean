module
public import OpenPacketExtractionExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ConeCoding
open PacketCut PacketJoin MenuCut Unfold CountablePackets
noncomputable section

section Directed
variable {X Y : Type u} {G : SimpleGraph X} {H : SimpleGraph Y}
  {r : X} {p : Y} {hr : G.Preconnected} {hp : H.Preconnected}
  (f : G ↪g H) (hG : CycleFree G)
def LiftedForward (x y : X) : Prop := (rootOrientation H p hp (fun _ => True)).R (f x) (f y)

include hG in
theorem forward_edge
    (hReach : ∀ x, Relation.ReflTransGen (LiftedForward (p:=p) (hp:=hp) f) r x)
    {x y : X} (h : LiftedForward (p:=p) (hp:=hp) f x y) :
    (rootOrientation G r hr (fun _ => True)).R x y := by
  have go (x : X) (hx : Relation.ReflTransGen (LiftedForward (p:=p) (hp:=hp) f) r x) :
      ∀ y, LiftedForward (p:=p) (hp:=hp) f x y → (rootOrientation G r hr (fun _ => True)).R x y := by
    induction hx with
    | refl =>
      intro y hy
      have ha := f.map_rel_iff.mp (actual_wrapper_adj _ _ _ hy)
      rcases full_root_edge_direction G r hr hG ha with hd|hd
      · exact hd
      · have he : (choosePath hr r r).val = .nil :=
          hG.unique_walk_path _ _ (choosePath hr _ _).property Walk.IsPath.nil
        have hn := (rootOrientation G r hr (fun _ => True)).raises hd
        rw [MenuCut.root_rank_path_length,MenuCut.root_rank_path_length,he] at hn
        exact (Nat.not_lt_zero _ hn).elim
    | @tail x y hx hxy ih =>
      intro z hz
      have hxy' := ih y hxy
      have ha := f.map_rel_iff.mp (actual_wrapper_adj _ _ _ hz)
      rcases full_root_edge_direction G r hr hG ha with hd|hd
      · exact hd
      · have hxz : x = z := (rootOrientation G r hr (fun _ => True)).unique hxy' hd
        subst z
        exact (lt_asymm ((rootOrientation H p hp (fun _ => True)).raises hxy)
          ((rootOrientation H p hp (fun _ => True)).raises hz)).elim
  exact go x (hReach x) y h
end Directed

section Rebase
variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
  (b : Cardinal.{u}) (c : B) (parent : V)
  (hP : (FullOrientation S root hConn).R (.inl parent) (.inr c))
  (hFree : CycleFree S.incidence)
local notation "U" => openSystem S root hConn b c parent
local notation "f" => cone_incidence_subgraph S root hConn b c parent
def coneRoot : OpenPoints S root hConn b c parent := ⟨parent,Or.inr rfl⟩
local notation "p₀" => coneRoot S root hConn b c parent
local notation "hU" => open_cone_preconnected S root hConn b c parent hP

def coneNode (x : V ⊕ B) (h : InCone S root hConn b c x) :
    OpenPoints S root hConn b c parent ⊕ OpenTags S root hConn b c :=
  match x with
  | .inl p => .inl ⟨p,Or.inl h⟩
  | .inr t => .inr ⟨t,h⟩

theorem coneNode_eq (x : V ⊕ B) (h : InCone S root hConn b c x) :
    f (coneNode S root hConn b c parent x h) = x := by cases x <;> rfl

include hP in
theorem relative_reach (x : OpenPoints S root hConn b c parent ⊕ OpenTags S root hConn b c) :
    Relation.ReflTransGen (LiftedForward (p:=Sum.inl root) (hp:=hConn) f) (.inl p₀) x := by
  have hc (z : V ⊕ B) (hz : InCone S root hConn b c z) :
      Relation.ReflTransGen (LiftedForward (p:=Sum.inl root) (hp:=hConn) f) (.inl p₀)
        (coneNode S root hConn b c parent z hz) := by
    induction hz with
    | refl => exact Relation.ReflTransGen.refl.tail hP
    | @tail x y h he ih =>
      apply ih.tail
      unfold LiftedForward
      exact (coneNode_eq S root hConn b c parent x h).symm ▸
        (coneNode_eq S root hConn b c parent y (h.tail he)).symm ▸
        (show (FullOrientation S root hConn).R x y from ⟨trivial,he.2⟩)
  rcases x with (⟨x,h|h⟩|⟨t,ht⟩)
  · exact hc (.inl x) h
  · subst x
    exact .refl
  · exact hc (.inr t) ht

include hP hFree in
theorem relative_forward {x y : OpenPoints S root hConn b c parent ⊕ OpenTags S root hConn b c}
    (h : (FullOrientation S root hConn).R (f x) (f y)) :
    (FullOrientation U p₀ hU).R x y :=
  forward_edge f (open_incidence_acyclic S root hConn b c parent hFree)
    (relative_reach S root hConn b c parent hP) h

include hP hFree in
theorem relative_incoming (x : OpenPoints S root hConn b c parent) (hx : x.val ≠ parent) :
    (incoming (S:=U) (root:=p₀) (hConn:=hU) x).map Subtype.val =
      incoming (S:=S) (root:=root) (hConn:=hConn) x.val := by
  have hc : InCone S root hConn b c (.inl x.val) := x.property.resolve_right hx
  obtain ⟨t,ht⟩ := cone_point_predecessor S root hConn b c hc
  have h' : (FullOrientation U p₀ hU).R (.inr t) (.inl x) :=
    relative_forward S root hConn b c parent hP hFree (x := .inr t) (y := .inl x) ht
  rw [← actual_parent_iff.mpr h',← actual_parent_iff.mpr ht]
  rfl


def coneMap : System.Map U S where
  point := ⟨Subtype.val,Subtype.val_injective⟩
  tag := ⟨Subtype.val,Subtype.val_injective⟩
  mapMem := id
  mapEdge := id
  reflectEdge := fun _ _ h => h

include hP hFree in
theorem cone_onto : CountablePackets.OntoMembers (coneMap S root hConn b c parent) := by
  intro t
  ext x
  constructor
  · intro h
    exact ⟨⟨x,actual_members_in_open S root hConn b c parent hP hFree h⟩,h,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact hy

include hP hFree in
theorem cone_full (x : OpenPoints S root hConn b c parent) (hx : x.val ≠ parent)
    (hLt : childWeight S root hConn x.val < b) :
    FillsStar (U).graph S.graph (coneMap S root hConn b c parent).point x := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (openGraphMap S root hConn b c parent).map_adj hz
  · intro hy
    change S.graph.Adj x.val y at hy
    obtain ⟨t,ht⟩ := iSup_adj.mp hy
    have hc : InCone S root hConn b c (.inl x.val) := x.property.resolve_right hx
    have hT := internal_stays_whole S root hConn b c hFree hc hLt (S.supported ht).1
    let T : OpenTags S root hConn b c := ⟨t,hT⟩
    exact ⟨⟨y,actual_members_in_open S root hConn b c parent hP hFree (t:=T)
      (S.supported ht).2⟩,iSup_adj.mpr ⟨T,ht⟩,rfl⟩

include hP hFree in
theorem cone_out_small (x : OpenPoints S root hConn b c parent) (hx : x.val ≠ parent)
    (hLt : childWeight S root hConn x.val < b) :
    outgoingWeight U (incoming (root:=p₀) (hConn:=hU)) x =
      childWeight S root hConn x.val := by
  exact (Cardinal.mk_congr (outgoingOfFullStar (coneMap S root hConn b c parent)
    (incoming (root:=p₀) (hConn:=hU)) (incoming (root:=root) (hConn:=hConn)) hFree x
    (relative_incoming S root hConn b c parent hP hFree x hx).symm
    (cone_full S root hConn b c parent hP hFree x hx hLt))).trans
    (Cardinal.mk_congr (source_out_equiv hFree x.val))

include hP hFree in
theorem cone_out_exit (x : OpenPoints S root hConn b c parent) (hx : x.val ≠ parent)
    (hGe : b ≤ childWeight S root hConn x.val) :
    outgoingWeight U (incoming (root:=p₀) (hConn:=hU)) x = 0 := by
  classical
  have hx' : InCone S root hConn b c (.inl x.val) := x.property.resolve_right hx
  have hEmpty : IsEmpty (Outgoing U (incoming (root:=p₀) (hConn:=hU)) x) := by
    constructor
    rintro ⟨⟨t,y⟩,hy⟩
    have ho := exit_only_incoming S root hConn b c parent hP hFree hx' hGe t
      (S.supported y.property).1
    exact hy (actual_parent_iff.mpr (relative_forward S root hConn b c parent hP hFree
      (x:=.inr t) (y:=.inl x) ho))
  exact Cardinal.mk_eq_zero _

#print axioms cone_onto
#print axioms cone_out_small
#print axioms cone_out_exit

#print axioms relative_incoming
end Rebase
end
end IU.Root.BlockIncidence.ConeCoding
