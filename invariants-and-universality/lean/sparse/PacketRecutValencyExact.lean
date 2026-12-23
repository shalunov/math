module
public import PacketRecutExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenMenu.Packet
open PacketCut PacketJoin MenuCut ConeCoding Unfold CountablePackets
open IU.ValencyUpper MenuNormalization
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
variable {V B : Type u} {S : System V B} (e : A.sys.Map S) (ho : OntoMembers e)
variable (hc : S.incidence.Preconnected) (hf : CycleFree S.incidence)
variable (L : Laws S P κ m) (hm : m < b) (hb : ℵ₀ ≤ b)
local notation "r" => e.point A.parent

include ho hf L hm hb in
theorem recover_q_from_valency
    (hD : ∀ x, x ≠ A.parent → valency S.graph (e.point x) = A.wanted x)
    (hFull : ∀ x, x ≠ A.parent → A.wanted x ≤ m → FillsStar A.sys.graph S.graph e.point x)
    (x : A.points) (hx : x ≠ A.parent) :
    childWeight S r hc (e.point x) = A.q x := by
  let p := A.inTag
  let q := incoming (S:=S) (root:=r) (hConn:=hc)
  have hEq : outgoingWeight S q (e.point x) = childWeight S r hc (e.point x) :=
    Cardinal.mk_congr (source_out_equiv hf (e.point x))
  cases he : A.exit x with
  | none =>
    have hD' : valency S.graph (e.point x) = valency A.sys.graph x := by
      simpa only [Packet.wanted,he,Option.elim_none] using hD x hx
    have hStrict : m < valency A.sys.graph x → Cardinal.mk (Incoming A.sys p x) < valency A.sys.graph x := by
      intro hHi
      cases hOld : p x with
      | none =>
        rw [incomingNone_zero A.sys p x hOld]
        exact (show 0 ≤ m from zero_le).trans_lt hHi
      | some t =>
        have hM := actual_wrapper_adj _ _ _ (actual_parent_iff.mp hOld.symm)
        rw [Cardinal.mk_congr (incomingSomeEquiv A.sys p x hOld)]
        have ht := (A.legal t x hM hx).2
        rw [he] at ht
        exact ht hHi
    have hQ : outgoingWeight A.sys p x = outgoingWeight S q (e.point x) :=
      outgoing_weight_preserved e ho p q hf m x
        (incoming_respects_rooted_map e A.parent A.connected hc hf x) hD'.symm
        (fun h => hFull x hx (by simpa only [Packet.wanted,he,Option.elim_none] using h)) hStrict
    unfold Packet.q
    rw [he]
    exact hEq.symm.trans hQ.symm
  | some d =>
    have hd : valency S.graph (e.point x) = d.value := by
      simpa only [Packet.wanted,he,Option.elim_some] using hD x hx
    have hg := A.exitAbove x d he
    have hW := high_infinite_child_weight S r hc hf m
      (fun t y h => (L.legal t).2.2 y (L.clears t ▸ h) |>.2)
      (hm.trans_le (hg.trans_eq hd.symm)) (hb.trans (hg.trans_eq hd.symm))
    unfold Packet.q
    rw [he]
    exact hW.trans hd

include ho hf in
def recut_of_valency
    (hD : ∀ x, x ≠ A.parent → valency S.graph (e.point x) = A.wanted x)
    (hFull : ∀ x, x ≠ A.parent → A.wanted x ≤ m → FillsStar A.sys.graph S.graph e.point x) :
    A.Emb (A.readPacket e ho hc hf L hm hb) :=
  A.readEmb e ho hc hf L hm hb (A.recover_q_from_valency e ho hc hf L hm hb hD hFull) hFull

#print axioms recut_of_valency
end
end IU.Root.BlockIncidence.OpenMenu.Packet
