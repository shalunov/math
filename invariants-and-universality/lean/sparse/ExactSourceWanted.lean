module
public import TypedSourceGraftIsoExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.VariableSourcePacket
open PacketCut PacketJoin MenuCut Unfold OpenMenu ConeCoding VariablePacketCut ActualVariableCut MenuNormalization
open IU.ValencyUpper OpenReceiver PacketGraft CountablePackets
noncomputable section
variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
variable (b₀ : Cardinal.{u}) (hFree : CycleFree S.incidence)
variable (R : RootBridge S root hConn)
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (L : Laws S P κ m)
variable (hm : m < b₀) (hb : ℵ₀ ≤ b₀) (hκ : b₀ < κ)
local notation "K" => Key S root hConn b₀
local notation "F" => VariableSourceFrame.frame S root hConn b₀
local notation "C" => choice S root hConn b₀ hFree R L hm hb
local notation "T" => demand S root hConn b₀ hFree R L hm hb hκ
local notation "sz" => level S root hConn b₀
local notation "hm₁" => mBelow S root hConn b₀ hm
local notation "hb₁" => infinite S root hConn b₀ hb
local notation "sp" => packet S root hConn b₀ hFree R L hm hb
local notation "sn" => scalePacket S root hConn b₀ hFree R L hm hb hκ
local notation "ep" => pointCode S root hConn b₀ hFree R L hm hb
local notation "pf" => finalPoint S root hConn b₀ hFree R L hm hb hκ
local notation "A" => rename S root hConn b₀ hFree R L hm hb hκ

theorem local_original_valency (i : K) (x : VariableSourceFrame.Points S root hConn b₀ i)
    (hx : x.val ≠ (C i).parent) :
    (sn i).wanted (pf i x) = valency S.graph x.val := by
  let b := sz i
  let p := (C i).parent
  let c := (C i).tag
  let U := openSystem S root hConn b c p
  let a := inclPoint S root hConn b₀ hFree R L hm hb i x
  let e := pointRename S root hConn b c p hFree L (hm₁ i) (hb₁ i) (C i).startBound
  let t := tagRename S root hConn b c p hFree L (hm₁ i) (hb₁ i) (C i).startBound
  have hR := transport_wanted (DegreeCode.value_encode κ (sz i)
    (scale_lt_ambient S root hConn b₀ hκ hFree L.valency_lt i.val)).symm (ep i x)
  change (sn i).wanted (pf i x) = valency S.graph x.val
  refine (show (sn i).wanted (pf i x) = (sp i).wanted (ep i x) from hR).trans ?_
  change ((sp i).exit (e a)).elim (valency (Relabel.system U e t).graph (e a)) DegreeCode.value = _
  rw [show (sp i).exit (e a) = label S root hConn b c p hFree L a from
    actual_exit S root hConn b c p (C i).hP hFree L (hm₁ i) (hb₁ i)
      (C i).startBound (C i).parentBelow a]
  have hV : valency U.graph a = valency (Relabel.system U e t).graph (e a) :=
    valency_iso (Relabel.graphIso U e t) a
  rw [← hV]
  exact wanted_cone S root hConn b c p (C i).hP hFree L (hm₁ i) (hb₁ i) a hx

theorem actual_nonparent_of_retained (w : (F).Points)
    (h : ¬((T).up ((A).points w).fst = none ∧
      ((A).points w).2.val = ((T).pkt ((A).points w).1).parent)) :
    w.2.val.val ≠ (C w.1).parent := by
  rcases w with ⟨i,x⟩
  change ¬((T).up i = none ∧ pf i x.val = (sn i).parent) at h
  intro hx
  rcases (C i).parentCell with ⟨hI,_,_⟩|⟨hI,_,_⟩
  · have hu : (F).up i = none := by
      cases he : (F).up i with
      | none => rfl
      | some y =>
        have hh := VariableSourceFrame.up_external S root hConn b₀ he
        unfold VariableSourceFrame.External at hh
        rw [hI] at hh
        exact (root_no_predecessor S root hConn hFree ⟨_,hh⟩).elim
    have hP : ep i x.val = (sp i).parent := by
      apply congrArg (pointRename S root hConn (sz i) (C i).tag (C i).parent hFree L
        (hm₁ i) (hb₁ i) (C i).startBound)
      exact Subtype.ext hx
    apply h ⟨up_none S root hConn b₀ hFree R L hm hb hκ i hu,?_⟩
    change transportPoint (DegreeCode.value_encode κ (sz i) _).symm (ep i x.val) = _
    rw [hP]
    exact transport_parent (DegreeCode.value_encode κ (sz i) _).symm
  · have hE : VariableSourceFrame.External S root hConn b₀ i x.val.val := by
      unfold VariableSourceFrame.External
      rw [hI,hx]
      exact (C i).hP
    exact x.property (((VariableSourceFrame.slot_iff S root hConn b₀ i x.val).mpr hE).symm)

theorem actual_graft_degree (y : (T).graft.Points)
    (h : ¬((T).up y.1 = none ∧ y.2.val = ((T).pkt y.1).parent)) :
    valency (T).graft.gluedSystem.graph y = ((T).pkt y.1).wanted y.2.val := by
  obtain ⟨x,rfl⟩ := (A).points.surjective y
  have hx := actual_nonparent_of_retained S root hConn b₀ hFree R L hm hb hκ x h
  let g := (A).graphIso (glues S root hConn b₀ hFree R L hm hb hκ)
  let f := VariableSourceFrame.exact_graph S root hConn b₀ hFree
  have hV : valency S.graph x.2.val.val = valency (F).gluedSystem.graph x :=
    valency_iso f ((VariableSourceFrame.pointEquiv S root hConn b₀) x) |>.trans
      (congrArg (valency (F).gluedSystem.graph) ((VariableSourceFrame.pointEquiv S root hConn b₀).symm_apply_apply x))
  exact (valency_iso g x).symm.trans (hV.symm.trans
    (local_original_valency S root hConn b₀ hFree R L hm hb hκ x.1 x.2.val hx).symm)

theorem retained_not_local_parent (x : (T).graft.Points)
    (h : ¬((T).up x.1 = none ∧ x.2.val = ((T).pkt x.1).parent)) :
    x.2.val ≠ ((T).pkt x.1).parent := by
  intro he
  cases hu : (T).up x.1 with
  | none => exact h ⟨hu,he⟩
  | some z =>
    have hx := x.2.property
    apply hx
    change some x.2.val = (T).port x.1
    rw [Demand.port,hu]
    exact congrArg some he

#print axioms actual_graft_degree
#print axioms retained_not_local_parent
end
end IU.Root.BlockIncidence.VariableSourcePacket
