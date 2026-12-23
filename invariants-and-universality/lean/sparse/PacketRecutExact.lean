module
public import ActualOpenPacketCodeExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenMenu.Packet
open PacketCut PacketJoin MenuCut ConeCoding Unfold CountablePackets
open IU.ValencyUpper
open MenuNormalization
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
variable {V B : Type u} {S : System V B} (e : A.sys.Map S) (ho : OntoMembers e)
variable (hc : S.incidence.Preconnected) (hf : CycleFree S.incidence)
variable (L : Laws S P κ m) (hm : m < b) (hb : ℵ₀ ≤ b)
local notation "r" => e.point A.parent
local notation "c" => e.tag A.first
local notation "QS" => FullOrientation S r hc
local notation "QA" => FullOrientation A.sys A.parent A.connected
local notation "H" => openSystem S r hc b c r
local notation "w" => childWeight S r hc

theorem no_forward_exit {x : A.points} {y : A.tags}
    (h : (QA).R (.inl x) (.inr y)) {d} (he : A.exit x = some d) : False := by
  have hx : x ∈ A.sys.members y := actual_wrapper_adj _ _ _ h
  have hS : x ∈ (A.sys.piece y).support := A.clears y ▸ hx
  obtain ⟨z,hz⟩ := hS
  let out : Outgoing A.sys A.inTag x :=
    ⟨⟨y,⟨z,hz⟩⟩,(actual_child_iff A.acyclic hx).mpr h⟩
  have hn : Cardinal.mk (Outgoing A.sys A.inTag x) ≠ 0 := Cardinal.mk_ne_zero_iff.mpr ⟨out⟩
  exact hn (A.exitTerminal x d he)

include hf in
theorem root_step : (QS).R (.inl r) (.inr c) :=
  rooted_edge_preserved e A.parent A.connected hc hf ((A.root_leaf_tag).mpr rfl)

include hf in
theorem target_cone (hW : ∀ x, x ≠ A.parent → w (e.point x) = A.q x)
    (z : A.points ⊕ A.tags) (hz : z ≠ .inl A.parent) :
    InCone S r hc b c (e.incidenceHom z) := by
  induction he : (QA).rank z using Nat.strong_induction_on generalizing z with
  | h n ih =>
    obtain ⟨x,hx⟩ := rootOrientation_parent_exists A.sys.incidence (.inl A.parent) A.connected A.acyclic hz
    by_cases hP : x = .inl A.parent
    · rw [hP] at hx
      rcases z with (y|t)
      · exact (show False from actual_wrapper_adj _ _ _ hx).elim
      · have h := (A.root_leaf_tag).mp hx
        subst t
        exact .refl
    · have hI := ih _ (((QA).raises hx).trans_eq he) x hP rfl
      have hX := rooted_edge_preserved e A.parent A.connected hc hf hx
      apply hI.tail
      refine ⟨?_,hX.2⟩
      rcases x with (x|t)
      · rcases z with (y|t)
        · exact (show False from actual_wrapper_adj _ _ _ hx).elim
        · have hN : x ≠ A.parent := fun hh => hP (congrArg Sum.inl hh)
          change w (e.point x) < b
          rw [hW x hN]
          cases hE : A.exit x with
          | none =>
            unfold Packet.q
            rw [hE]
            exact A.insideBelow x hN hE
          | some d => exact (A.no_forward_exit hx hE).elim
      · trivial

include hf in
def readPoint (hW : ∀ x, x ≠ A.parent → w (e.point x) = A.q x) (x : A.points) :
    OpenPoints S r hc b c r :=
  ⟨e.point x,if h : x = A.parent then Or.inr (congrArg e.point h)
    else Or.inl (A.target_cone e hc hf hW (.inl x) (fun hh => h (Sum.inl.inj hh)))⟩

include hf in
def readTag (hW : ∀ x, x ≠ A.parent → w (e.point x) = A.q x) (t : A.tags) :
    OpenTags S r hc b c := ⟨e.tag t,A.target_cone e hc hf hW (.inr t) (by intro h; cases h)⟩

include hf in
def coneMapExact (hW : ∀ x, x ≠ A.parent → w (e.point x) = A.q x) :
    A.sys.Map H where
  point := ⟨A.readPoint e hc hf hW,fun _ _ h => e.point.injective (congrArg Subtype.val h)⟩
  tag := ⟨A.readTag e hc hf hW,fun _ _ h => e.tag.injective (congrArg Subtype.val h)⟩
  mapMem := fun h => e.mapMem h
  mapEdge := fun h => e.mapEdge h
  reflectEdge := fun h₁ h₂ h => e.reflectEdge h₁ h₂ h

include hf ho in
theorem coneMapExact_onto (hW : ∀ x, x ≠ A.parent → w (e.point x) = A.q x) :
    OntoMembers (A.coneMapExact e hc hf hW) := by
  intro t
  ext x
  constructor
  · intro h
    have hx : x.val ∈ e.point '' A.sys.members t :=
      ho t ▸ (show x.val ∈ S.members (e.tag t) from h)
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨y,hy,Subtype.ext he⟩
  · rintro ⟨z,hz,rfl⟩
    exact e.mapMem hz

include ho in
theorem cone_first_bound : Cardinal.mk (S.members c) ≤ b := by
  rw [ho A.first]
  exact Cardinal.mk_image_le.trans ((Cardinal.mk_subtype_le _).trans A.point_bound)

include ho in
theorem cone_first_degree : valency (S.piece c) r < b := by
  have hI := Cardinal.mk_congr (pieceStarEquiv e ho A.first A.parent)
  exact hI.symm.trans_lt ((Cardinal.mk_le_mk_of_subset (fun _ h => A.sys.piece_le _ h)).trans_lt A.parentBelow)

include hf ho in
def readPacket : Packet P κ m b :=
  actualPacket S r hc b c r (A.root_step e hc hf) hf L hm hb
    (A.cone_first_bound e ho) (A.cone_first_degree e ho)

include hf ho in
def readEmb (hW : ∀ x, x ≠ A.parent → w (e.point x) = A.q x)
    (hFull : ∀ x, x ≠ A.parent → A.wanted x ≤ m → FillsStar A.sys.graph S.graph e.point x) :
    A.Emb (A.readPacket e ho hc hf L hm hb) := by
  let C := A.readPacket e ho hc hf L hm hb
  let hP := A.root_step e hc hf
  let hS := A.cone_first_bound e ho
  let hV := A.cone_first_degree e ho
  let er := pointRename S r hc b c r hf L hm hb hS
  let tr := tagRename S r hc b c r hf L hm hb hS
  let f := A.coneMapExact e hc hf hW
  let g := Relabel.map H er tr
  have hn (x : A.points) (hx : x ≠ A.parent) : (f.point x).val ≠ r :=
    fun h => hx (e.point.injective h)
  refine ⟨mapComp f g,mapComp_onto f g (A.coneMapExact_onto e ho hc hf hW) (Relabel.onto H er tr),?_,?_,?_,?_⟩
  · exact congrArg er (Subtype.ext rfl)
  · intro x
    change C.exit (er (f.point x)) = A.exit x
    have hE : C.exit (er (f.point x)) = label S r hc b c r hf L (f.point x) :=
      actual_exit S r hc b c r hP hf L hm hb hS hV (f.point x)
    rw [hE]
    by_cases hx : x = A.parent
    · subst x
      rw [A.parentLabel]
      unfold label
      exact dite_eq_right (fun h => h.1 rfl)
    · have hF := hW x hx
      cases hL : A.exit x with
      | none =>
        have hq : A.q x < b := by
          unfold Packet.q
          rw [hL]
          exact A.insideBelow x hx hL
        unfold label
        exact dite_eq_right (fun h => hq.not_ge (hF ▸ h.2))
      | some d =>
        have hq : b ≤ w (e.point x) := hF.symm ▸ (show b ≤ A.q x by
          simpa only [Packet.q,hL,Option.elim_some] using A.exitAbove x d hL)
        have hh : (f.point x).val ≠ r ∧ b ≤ w (f.point x).val := ⟨hn x hx,hq⟩
        unfold label
        rw [dite_eq_left hh]
        apply congrArg some
        apply DegreeCode.value_injective
        rw [DegreeCode.value_encode]
        change w (e.point x) = d.value
        simpa only [Packet.q,hL,Option.elim_some] using hF
  · intro x hx
    exact (actual_q S r hc b c r hP hf L hm hb hS hV (f.point x) (hn x hx)).trans (hW x hx)
  · intro x hx hB
    have hF : FillsStar A.sys.graph (H).graph f.point x := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact f.graphHom.map_adj hz
      · intro h
        have hY : y.val ∈ S.graph.neighborSet (e.point x) :=
          (openGraphMap S r hc b c r).map_adj h
        rw [← hFull x hx hB] at hY
        obtain ⟨z,hz,he⟩ := hY
        exact ⟨z,hz,Subtype.ext he⟩
    change (fun y => g.point (f.point y)) '' A.sys.graph.neighborSet x = _
    have hG := Relabel.graph_full H er tr (f.point x)
    calc
      _ = g.point '' (f.point '' A.sys.graph.neighborSet x) := (Set.image_image ..).symm
      _ = _ := (congrArg (g.point '' ·) hF).trans hG

#print axioms readEmb
end
end IU.Root.BlockIncidence.OpenMenu.Packet
