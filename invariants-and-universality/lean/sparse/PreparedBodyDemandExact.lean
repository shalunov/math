module
public import TerminalBodyConeExact
public import TrueTerminalLeafExact
public import HighVertexExitExact
public import ExactSourceDummy
public import SourceCapacitiesExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open PacketCut PacketJoin MenuCut ActualVariableCut VariableSourcePacket ConeCoding OpenReceiver
noncomputable section
variable {P : Palette.{u}} {κ m b k : Cardinal.{u}} (A : Packet P κ m b)
variable (hM : ℵ₀ ≤ m) (hm : m < k) (hk : k < b) (hb : b < κ)
variable (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m)
local notation "U₀" => rootedSystem A
local notation "Rb" => rootedBridge A
abbrev sourceTwoLe (h : ℵ₀ ≤ m) : 2 ≤ m :=
  (by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans h
local notation "Lc" => rootedLaws A (sourceTwoLe hM) (hM.trans (hm.le.trans hk.le)) hb hC
local notation "cn" => rootConn A
local notation "cf" => rootFree A
local notation "DK" => Key (U₀) none cn k

abbrev sourceDemand := demand (U₀) none cn k cf Rb Lc hm (hM.trans hm.le) (hk.trans hb)
local notation "D₀" => sourceDemand A hM hm hk hb hC
local notation "sz" => level (U₀) none cn k
local notation "Ch" => choice (U₀) none cn k cf Rb Lc hm (hM.trans hm.le)

theorem one_start (i j : (D₀).Index) (hi : (D₀).up i = none) (hj : (D₀).up j = none) :
    i = j :=
  coded_start_unique (U₀) none cn k cf Rb Lc hm (hM.trans hm.le) (hk.trans hb) i j hi hj

theorem source_scale_ge (i : (D₀).Index) : k ≤ ((D₀).scale i).value := by
  have he : ((D₀).scale i).value = sz i := DegreeCode.value_encode κ _
    (scale_lt_ambient (U₀) none cn k (hk.trans hb) cf (Lc).valency_lt i.val)
  exact (scale_ge_start (U₀) none cn k i.val).trans_eq he.symm

theorem source_child_bound (i : (D₀).Index) (x : (D₀).X i) (d : DegreeCode κ)
    (hx : ((D₀).pkt i).exit x = some d) : Cardinal.mk ((D₀).Children ⟨i,x⟩) ≤ d.value :=
  ScaleDemandPool.SourceRoot.child_card_le (U₀) none cn k cf Rb Lc hm
    (hM.trans hm.le) (hk.trans hb) i x d hx

theorem source_atlevel_bound (d : DegreeCode κ) : Cardinal.mk ((D₀).AtLevel d) ≤ d.value := by
  by_cases hInf : ℵ₀ ≤ d.value
  · refine (D₀).exact_budget (source_child_bound A hM hm hk hb hC) d hInf ?_
    have hs : Subsingleton {i : (D₀).StartsSet // ((D₀).scale i.val).value ≤ d.value} :=
      ⟨fun a b => Subtype.ext (Subtype.ext (one_start A hM hm hk hb hC _ _ a.val.property b.val.property))⟩
    let f (_ : {i : (D₀).StartsSet // ((D₀).scale i.val).value ≤ d.value}) : ULift.{u} Unit := ⟨()⟩
    exact (Cardinal.mk_le_of_injective (f:=f) (fun _ _ _ => @Subsingleton.elim _ hs _ _)).trans
      (BridgePacket.tag_size.trans_le ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hInf))
  · have hN : IsEmpty ((D₀).AtLevel d) := ⟨fun i => hInf
      (hM.trans (hm.le.trans ((source_scale_ge A hM hm hk hb hC i.val).trans_eq
        (congrArg DegreeCode.value i.property))))⟩
    simp

theorem high_source_two (i : (D₀).Index) (hi : b ≤ ((D₀).scale i).value) :
    Body.TwoPoint ((D₀).pkt i) := by
  have he : ((D₀).scale i).value = sz i := DegreeCode.value_encode κ _
    (scale_lt_ambient (U₀) none cn k (hk.trans hb) cf (Lc).valency_lt i.val)
  have hi' : b ≤ sz i := hi.trans_eq he
  have hq : sz i = childWeight (U₀) none cn (Ch i).parent := by
    rcases (Ch i).parentCell with h|h
    · have he : sz i = k := by
        change (cutCell (U₀) none cn k i.val).scale = k
        rw [h.1,root_state (U₀) none cn k cf]
      exact (hk.not_ge (hi'.trans_eq he)).elim
    · exact h.2.1
  have hh := child_weight_below_degree (U₀) none cn (fun {s t u v} h k =>
    InternalSparse.tag_unique (U₀) cf h.ne ((U₀).supported h).1 ((U₀).supported h).2
      ((U₀).supported k).1 ((U₀).supported k).2) (Ch i).parent
  have dh := high_vertex_from_exit A hM (hm.trans hk) (hM.trans (hm.le.trans hk.le)) hC
    (hi'.trans (hq.trans_le hh))
  obtain ⟨x,d,hP,hE⟩ := dh
  have hF := (Ch i).hP
  rw [hP] at hF
  obtain ⟨y,hX,hTag,hY⟩ := terminal_shape A hE hF
  rw [← hP] at hX hTag
  have hZ : Body.TwoPoint (packet (U₀) none cn k cf Rb Lc hm (hM.trans hm.le) i) :=
    Body.terminal_packet_is_two (hF:=cf) (Ch i).hP hX hTag hY Lc
      (mBelow (U₀) none cn k hm i) (infinite (U₀) none cn k (hM.trans hm.le) i)
      (Ch i).startBound (Ch i).parentBelow
  change Body.TwoPoint (scalePacket (U₀) none cn k cf Rb Lc hm (hM.trans hm.le) (hk.trans hb) i)
  have move {a d : Cardinal.{u}} {B : Packet P κ m a} (h : a = d) :
      Body.TwoPoint (h ▸ B) ↔ Body.TwoPoint B := by subst d; rfl
  unfold scalePacket
  exact (move _).mpr hZ

#print axioms source_atlevel_bound
#print axioms high_source_two
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
