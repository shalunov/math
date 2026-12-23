module
public import ExactSourceWanted
public import StrippedReceiverExact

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
local notation "Ren" => rename S root hConn b₀ hFree R L hm hb hκ
local notation "iso" => exactSource S root hConn b₀ hFree R L hm hb hκ

include hFree in
theorem raw_start_iff (i : K) : (F).up i = none ↔ i.val = .inl root := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x,t,he,hP,_,_⟩ := parent_of_nonroot_key S root hConn b₀ hFree i hn
    have hE : VariableSourceFrame.External S root hConn b₀ i x := by
      unfold VariableSourceFrame.External
      rwa [he]
    have hh := VariableSourceFrame.up_pick S root hConn b₀ hE
    rw [show VariableSourceFrame.up S root hConn b₀ i = none from h] at hh
    cases hh
  · intro h
    cases he : (F).up i with
    | none => rfl
    | some w =>
      have hh := VariableSourceFrame.up_external S root hConn b₀ he
      unfold VariableSourceFrame.External at hh
      rw [h] at hh
      exact (root_no_predecessor S root hConn hFree ⟨_,hh⟩).elim

include hFree R L hm hb hκ in
theorem coded_start_iff (i : K) : (T).up i = none ↔ i.val = .inl root := by
  refine (raw_start_iff S root hConn b₀ hFree i).symm.trans ?_ |>.symm
  constructor
  · exact up_none S root hConn b₀ hFree R L hm hb hκ i
  · intro h
    cases hR : (F).up i with
    | none => rfl
    | some x =>
      rcases x with ⟨j,y⟩
      rw [up_some S root hConn b₀ hFree R L hm hb hκ i j y hR] at h
      cases h

include hFree R L hm hb hκ in
theorem coded_start_value (i : K) (h : (T).up i = none) :
    ((T).scale i).value = b₀ := by
  change (scale S root hConn b₀ hFree L hκ i).value = b₀
  have hI := (coded_start_iff S root hConn b₀ hFree R L hm hb hκ i).mp h
  have hV : (scale S root hConn b₀ hFree L hκ i).value = sz i :=
    DegreeCode.value_encode κ _ (scale_lt_ambient S root hConn b₀ hκ hFree L.valency_lt i.val)
  rw [hV]
  change (cutCell S root hConn b₀ i.val).scale = _
  rw [hI,root_state S root hConn b₀ hFree]

include hFree R L hm hb hκ in
theorem coded_start_unique (i j : K) (hi : (T).up i = none) (hj : (T).up j = none) : i = j :=
  Subtype.ext (((coded_start_iff S root hConn b₀ hFree R L hm hb hκ i).mp hi).trans
    ((coded_start_iff S root hConn b₀ hFree R L hm hb hκ j).mp hj).symm)

include hFree R L hm hb hκ in
theorem source_removed_iff (x : V) : (T).removed (iso x) ↔ x = root := by
  let i := VariableSourceFrame.key S root hConn b₀ (.inl x)
  let z : VariableSourceFrame.Points S root hConn b₀ i := ⟨x,Or.inl rfl⟩
  change (T).up i = none ∧ pf i z = (sn i).parent ↔ x = root
  have hRoot {y : V} (he : (C i).parent = y) :
      pf i z = (sn i).parent ↔ x = y := by
    let a := inclPoint S root hConn b₀ hFree R L hm hb i z
    let e := pointRename S root hConn (sz i) (C i).tag (C i).parent hFree L
      (hm₁ i) (hb₁ i) (C i).startBound
    let d := transportPoint (A:=sp i) (DegreeCode.value_encode κ (sz i)
      (scale_lt_ambient S root hConn b₀ hκ hFree L.valency_lt i.val)).symm
    let o := coneRoot S root hConn (sz i) (C i).tag (C i).parent
    have hParent : d (e o) = (sn i).parent := transport_parent _
    rw [← hParent]
    change d (e a) = d (e o) ↔ _
    exact ⟨fun h => (congrArg Subtype.val (e.injective (d.injective h))).trans he,
      fun hx => congrArg (fun x => d (e x)) (Subtype.ext (hx.trans he.symm))⟩
  constructor
  · rintro ⟨hu,hp⟩
    have hi := (coded_start_iff S root hConn b₀ hFree R L hm hb hκ i).mp hu
    have hS' := (C i).parentCell.resolve_right (fun h => by have he := h.1; rw [hi] at he; cases he)
    exact (hRoot hS'.2.1).mp hp
  · intro h
    have hi : i.val = .inl root := by
      change (cutCell S root hConn b₀ (.inl x)).head = _
      rw [h,root_state S root hConn b₀ hFree]
    have hS' := (C i).parentCell.resolve_right (fun h => by have he := h.1; rw [hi] at he; cases he)
    exact ⟨(coded_start_iff S root hConn b₀ hFree R L hm hb hκ i).mpr hi,(hRoot hS'.2.1).mpr h⟩

#print axioms source_removed_iff
#print axioms coded_start_value

end
end IU.Root.BlockIncidence.VariableSourcePacket
