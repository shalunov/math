module
public import ConeRebasedWeightsExact
public import RelabeledPacketSystemExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ConeCoding
open PacketCut PacketJoin MenuCut Unfold CountablePackets OpenMenu OrdinaryBlocks MenuNormalization
open IU.ValencyUpper
noncomputable section
variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
  (b : Cardinal.{u}) (c : B) (parent : V)
  (hP : (FullOrientation S root hConn).R (.inl parent) (.inr c))
  (hFree : CycleFree S.incidence)
local notation "U" => openSystem S root hConn b c parent
local notation "p₀" => coneRoot S root hConn b c parent
local notation "hU" => open_cone_preconnected S root hConn b c parent hP
local notation "C" => (Subtype.mk c Relation.ReflTransGen.refl : OpenTags S root hConn b c)
local notation "F" => coneMap S root hConn b c parent

structure Laws (P : Palette.{u}) (κ m : Cardinal.{u}) where
  whole : ∀ t, Nonseparable (S.piece t)
  clears : ∀ t, S.members t = (S.piece t).support
  legal : ∀ t, LegalBlock S.graph P m (S.piece t)
  valency_lt : ∀ x, valency S.graph x < κ

include hFree in
theorem cone_sizes {P : Palette.{u}} {m κ : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b) (hb : ℵ₀ ≤ b) (hC : Cardinal.mk (S.members c) ≤ b) :
    Cardinal.mk (OpenPoints S root hConn b c parent) ≤ b ∧
      Cardinal.mk (OpenTags S root hConn b c) ≤ b := by
  apply open_sizes S root hConn b c parent hb
  exact bounded_forward_from_block S root hConn hFree m b hb hm
    (fun t x h => by
      have hx : x ∈ (S.piece t).support := L.clears t ▸ h
      simpa only [L.clears t] using (L.legal t).2.2 x hx)
    (fun hf t => (L.clears t).symm ▸ (L.legal t).2.1 hf)
    (fun t x hx => (show x ∈ (S.piece t).support from L.clears t ▸ hx)) c hC

include hP hFree in
theorem cone_clear {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (t : OpenTags S root hConn b c) :
    (U).members t = ((U).piece t).support := by
  ext x
  constructor
  · intro h
    have hs : x.val ∈ (S.piece t.val).support := L.clears t.val ▸ h
    obtain ⟨y,hy⟩ := hs
    exact ⟨⟨y,actual_members_in_open S root hConn b c parent hP hFree
      (t:=t) (S.supported hy).2⟩,hy⟩
  · rintro ⟨y,hy⟩
    exact (U).supported hy |>.1

include hP hFree in
def coneSupportIso {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (t : OpenTags S root hConn b c) :
    ((U).piece t).induce ((U).piece t).support ≃g
      (S.piece t.val).induce (S.piece t.val).support where
  toFun x := ⟨x.val.val,by
    have h := x.property
    have hc : x.val ∈ (U).members t := (cone_clear S root hConn b c parent hP hFree L t).symm ▸ h
    exact L.clears t.val ▸ (show x.val.val ∈ S.members t.val from hc)⟩
  invFun y := ⟨⟨y.val,actual_members_in_open S root hConn b c parent hP hFree (t:=t)
    ((L.clears t.val).symm ▸ y.property)⟩,by
    have hm : y.val ∈ S.members t.val := (L.clears t.val).symm ▸ y.property
    exact (cone_clear S root hConn b c parent hP hFree L t) ▸ (show _ ∈ (U).members t from hm)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := Iff.rfl

include hP hFree in
theorem cone_parent_only (t : OpenTags S root hConn b c) :
    p₀ ∈ (U).members t ↔ t = C := by
  constructor
  · intro h
    exact Subtype.ext (external_tag_unique S root hConn b c parent hP hFree h)
  · rintro rfl
    exact actual_wrapper_adj S.incidence (.inl root) hConn hP

include hP hFree in
theorem cone_parent_degree :
    valency (U).graph p₀ = valency (S.piece c) parent := by
  have he : (U).graph.neighborSet p₀ = ((U).piece C).neighborSet p₀ := by
    ext x
    constructor
    · intro h
      obtain ⟨t,ht⟩ := iSup_adj.mp h
      have ht' := (cone_parent_only S root hConn b c parent hP hFree t).mp ((U).supported ht).1
      exact ht' ▸ ht
    · exact fun h => (U).piece_le C h
  unfold valency
  rw [he]
  exact Cardinal.mk_congr (pieceStarEquiv F (cone_onto S root hConn b c parent hP hFree) C p₀)

def label {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (x : OpenPoints S root hConn b c parent) : Option (DegreeCode κ) :=
  if _h : x.val ≠ parent ∧ b ≤ childWeight S root hConn x.val then
    some (DegreeCode.encode κ (childWeight S root hConn x.val)
      ((child_weight_below_degree S root hConn (fun {_ _ _ _} a d =>
          InternalSparse.tag_unique S hFree a.ne (S.supported a).1 (S.supported a).2
            (S.supported d).1 (S.supported d).2) x.val).trans_lt (L.valency_lt x.val)))
  else none

include hFree in
theorem label_some {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    {x : OpenPoints S root hConn b c parent} {d}
    (h : label S root hConn b c parent hFree L x = some d) :
    x.val ≠ parent ∧ b ≤ childWeight S root hConn x.val ∧ d.value = childWeight S root hConn x.val := by
  unfold label at h
  split at h
  · exact ⟨‹_ ∧ _›.1,‹_ ∧ _›.2,by rw [← Option.some.inj h,DegreeCode.value_encode]⟩
  · cases h

include hFree in
theorem label_none {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    {x : OpenPoints S root hConn b c parent} (h : x.val ≠ parent)
    (he : label S root hConn b c parent hFree L x = none) :
    childWeight S root hConn x.val < b := by
  unfold label at he
  split at he
  · cases he
  · exact lt_of_not_ge (fun hh => ‹¬(_ ∧ _)› ⟨h,hh⟩)

include hP hFree in
theorem wanted_cone {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b) (hb : ℵ₀ ≤ b)
    (x : OpenPoints S root hConn b c parent) (hx : x.val ≠ parent) :
    (label S root hConn b c parent hFree L x).elim (valency (U).graph x) DegreeCode.value =
      valency S.graph x.val := by
  cases he : label S root hConn b c parent hFree L x with
  | none =>
    exact internal_all_neighbors S root hConn b c parent hP hFree (x.property.resolve_right hx)
      (label_none S root hConn b c parent hFree L hx he)
  | some d =>
    obtain ⟨_,hG,hq⟩ := label_some S root hConn b c parent hFree L he
    change d.value = valency S.graph x.val
    have hqD := child_weight_below_degree S root hConn (fun {_ _ _ _} a d =>
      InternalSparse.tag_unique S hFree a.ne (S.supported a).1 (S.supported a).2
        (S.supported d).1 (S.supported d).2) x.val
    exact hq.trans (high_infinite_child_weight S root hConn hFree m
      (fun t x hx => (L.legal t).2.2 x (L.clears t ▸ hx) |>.2)
      (hm.trans_le (hG.trans hqD)) (hb.trans (hG.trans hqD)))


include hP hFree in
def pointRename {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b) (hb : ℵ₀ ≤ b) (hC : Cardinal.mk (S.members c) ≤ b) :=
  Relabel.asSmall (cone_sizes S root hConn b c parent hFree L hm hb hC).1

include hP hFree in
def tagRename {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b) (hb : ℵ₀ ≤ b) (hC : Cardinal.mk (S.members c) ≤ b) :=
  Relabel.asSmall (cone_sizes S root hConn b c parent hFree L hm hb hC).2

include hP hFree in
def actualPacket {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b) (hb : ℵ₀ ≤ b) (hC : Cardinal.mk (S.members c) ≤ b)
    (hSmall : valency (S.piece c) parent < b) :
    Packet P κ m b := by
  let e := pointRename S root hConn b c parent hFree L hm hb hC
  let t := tagRename S root hConn b c parent hFree L hm hb hC
  let R := Relabel.system U e t
  let w := label S root hConn b c parent hFree L
  have hSize (a : OpenTags S root hConn b c) :
      Cardinal.mk (R.members (t a)) = Cardinal.mk (S.members a.val) := by
    exact (Cardinal.mk_congr (Relabel.memberEquiv U e t a)).symm.trans
      (by
        rw [cone_clear S root hConn b c parent hP hFree L a,L.clears a.val]
        exact Cardinal.mk_congr (coneSupportIso S root hConn b c parent hP hFree L a).toEquiv)
  have hL := open_incidence_acyclic S root hConn b c parent hFree
  have hW (x : OpenPoints S root hConn b c parent) :
      outgoingWeight U (incoming (root:=p₀) (hConn:=hU)) x =
      outgoingWeight R (incoming (root:=e p₀) (hConn:=Relabel.connected U e t hU)) (e x) :=
    Relabel.weight U e t x p₀ hU hL
  have hDegree (a : OpenTags S root hConn b c) (x : OpenPoints S root hConn b c parent) :
      valency (R.piece (t a)) (e x) = valency (S.piece a.val) x.val :=
    (valency_iso (Relabel.pieceIso U e t a) x).symm.trans
      (Cardinal.mk_congr (pieceStarEquiv F (cone_onto S root hConn b c parent hP hFree) a x))
  have hV (x : OpenPoints S root hConn b c parent) (hx : x.val ≠ parent) :
      (w x).elim (valency R.graph (e x)) DegreeCode.value = valency S.graph x.val := by
    have hh : valency R.graph (e x) = valency (U).graph x :=
      (valency_iso (Relabel.graphIso U e t) x).symm
    rw [hh]
    exact wanted_cone S root hConn b c parent hP hFree L hm hb x hx
  have hExit (x : OpenPoints S root hConn b c parent) : w (e.symm (e x)) = w x :=
    congrArg w (e.symm_apply_apply x)
  refine
    { points := _
      tags := _
      sys := R
      parent := e p₀
      first := t C
      exit := fun x => w (e.symm x)
      connected := Relabel.connected U e t hU
      acyclic := Relabel.acyclic U e t hL
      whole := ?_
      clears := ?_
      palette := ?_
      parentOnly := ?_
      parentBelow := ?_
      parentLabel := ?_
      exitAbove := ?_
      exitTerminal := ?_
      insideBelow := ?_
      finiteCut := ?_
      legal := ?_ }
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    exact InternalSparse.SparseConnector.nonseparable_iso (Relabel.pieceIso U e t a)
      (open_whole_pieces S root hConn b c parent hP hFree L.whole a)
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    ext x
    obtain ⟨x,rfl⟩ := e.surjective x
    exact (Relabel.member_iff U e t a x).trans
      (iff_of_eq (congrArg (x ∈ ·) (cone_clear S root hConn b c parent hP hFree L a))) |>.trans
      (Relabel.support_iff (Relabel.pieceIso U e t a) x).symm
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    have hIso := (Relabel.supportIso (Relabel.pieceIso U e t a)).symm.trans
      (coneSupportIso S root hConn b c parent hP hFree L a)
    exact (P.invariant hIso).mpr (L.legal a.val).1
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    exact (Relabel.member_iff U e t a p₀).trans
      ((cone_parent_only S root hConn b c parent hP hFree a).trans ⟨fun h => congrArg t h,fun h => t.injective h⟩)
  · exact (valency_iso (Relabel.graphIso U e t) p₀).symm.trans_lt
      ((cone_parent_degree S root hConn b c parent hP hFree).trans_lt hSmall)
  · rw [hExit]
    simp [w,label,coneRoot]
  · intro y d hy
    obtain ⟨x,rfl⟩ := e.surjective y
    change w (e.symm (e x)) = some d at hy
    rw [hExit] at hy
    obtain ⟨_,hGe,hd⟩ := label_some S root hConn b c parent hFree L hy
    exact hd.symm ▸ hGe
  · intro y d hy
    obtain ⟨x,rfl⟩ := e.surjective y
    change w (e.symm (e x)) = some d at hy
    rw [hExit] at hy
    obtain ⟨hx,hGe,_⟩ := label_some S root hConn b c parent hFree L hy
    exact (hW x).symm.trans (cone_out_exit S root hConn b c parent hP hFree x hx hGe)
  · intro y hy hZ
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : x.val ≠ parent := fun h => hy (congrArg e (Subtype.ext h))
    change w (e.symm (e x)) = none at hZ
    rw [hExit] at hZ
    have hLt := label_none S root hConn b c parent hFree L hx hZ
    exact (hW x).symm.trans_lt ((cone_out_small S root hConn b c parent hP hFree x hx hLt).trans_lt hLt)
  · intro hm₀ a
    obtain ⟨a,rfl⟩ := t.surjective a
    rw [hSize a,L.clears a.val]
    exact (L.legal a.val).2.1 hm₀
  · intro a y ha hy
    obtain ⟨a,rfl⟩ := t.surjective a
    obtain ⟨x,rfl⟩ := e.surjective y
    have hx : x.val ≠ parent := fun h => hy (congrArg e (Subtype.ext h))
    have hO : x.val ∈ (S.piece a.val).support :=
      L.clears a.val ▸ (show x.val ∈ S.members a.val from (Relabel.member_iff U e t a x).mp ha)
    dsimp only
    rw [hExit,hV x hx,hSize a,L.clears a.val,hDegree a x]
    exact (L.legal a.val).2.2 x.val hO


include hP hFree in
theorem actual_exit {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b) (hb : ℵ₀ ≤ b) (hC : Cardinal.mk (S.members c) ≤ b)
    (hSmall : valency (S.piece c) parent < b)
    (x : OpenPoints S root hConn b c parent) :
    (actualPacket S root hConn b c parent hP hFree L hm hb hC hSmall).exit
      (pointRename S root hConn b c parent hFree L hm hb hC x) =
      label S root hConn b c parent hFree L x := by
  let e := pointRename S root hConn b c parent hFree L hm hb hC
  change label S root hConn b c parent hFree L (e.symm (e x)) = _
  rw [e.symm_apply_apply]

include hP hFree in
theorem actual_q {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
    (hm : m < b) (hb : ℵ₀ ≤ b) (hC : Cardinal.mk (S.members c) ≤ b)
    (hSmall : valency (S.piece c) parent < b)
    (x : OpenPoints S root hConn b c parent) (hx : x.val ≠ parent) :
    (actualPacket S root hConn b c parent hP hFree L hm hb hC hSmall).q
      (pointRename S root hConn b c parent hFree L hm hb hC x) =
      childWeight S root hConn x.val := by
  let e := pointRename S root hConn b c parent hFree L hm hb hC
  let t := tagRename S root hConn b c parent hFree L hm hb hC
  let A := actualPacket S root hConn b c parent hP hFree L hm hb hC hSmall
  have hE : A.exit (e x) = label S root hConn b c parent hFree L x :=
    actual_exit S root hConn b c parent hP hFree L hm hb hC hSmall x
  change A.q (e x) = _
  unfold Packet.q
  rw [hE]
  cases hL : label S root hConn b c parent hFree L x with
  | none =>
    exact (Relabel.weight U e t x p₀ hU (open_incidence_acyclic S root hConn b c parent hFree)).symm.trans
      (cone_out_small S root hConn b c parent hP hFree x hx
        (label_none S root hConn b c parent hFree L hx hL))
  | some d => exact (label_some S root hConn b c parent hFree L hL).2.2

#print axioms actual_exit
#print axioms actual_q

#print axioms actualPacket

#print axioms coneSupportIso
#print axioms wanted_cone
end
end IU.Root.BlockIncidence.ConeCoding
