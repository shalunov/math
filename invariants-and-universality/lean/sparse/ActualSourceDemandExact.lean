module
public import VariableCellConesExact
public import AdmittedDemandExact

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
local notation "st" => cutCell S root hConn b₀
local notation "q" => childWeight S root hConn
local notation "F" => VariableSourceFrame.frame S root hConn b₀
local notation "C" => choice S root hConn b₀ hFree R L hm hb
local notation "Q" => orient S root hConn
abbrev level (i : K) := (st i.val).scale
local notation "sz" => level S root hConn b₀

include hm in
theorem mBelow (i : K) : m < sz i := hm.trans_le (scale_ge_start S root hConn b₀ i.val)
include hb in
theorem infinite (i : K) : ℵ₀ ≤ sz i := hb.trans (scale_ge_start S root hConn b₀ i.val)

local notation "hm₁" => mBelow S root hConn b₀ hm
local notation "hb₁" => infinite S root hConn b₀ hb

def scale (i : K) : DegreeCode κ :=
  DegreeCode.encode κ (sz i) (scale_lt_ambient S root hConn b₀ hκ hFree L.valency_lt i.val)

def packet (i : K) : Packet P κ m (sz i) :=
  actualPacket S root hConn (sz i) (C i).tag (C i).parent (C i).hP hFree L
    (hm₁ i) (hb₁ i) (C i).startBound (C i).parentBelow

def inclPoint (i : K) :
    VariableSourceFrame.Points S root hConn b₀ i ≃ OpenPoints S root hConn (sz i) (C i).tag (C i).parent :=
  (Equiv.refl V).subtypeEquiv (fun x => (C i).pointCell x)

def inclTag (i : K) :
    VariableSourceFrame.Tags S root hConn b₀ i ≃ OpenTags S root hConn (sz i) (C i).tag :=
  (Equiv.refl B).subtypeEquiv (fun x => (C i).tagCell x)

def pointCode (i : K) :
    VariableSourceFrame.Points S root hConn b₀ i ≃ ((packet S root hConn b₀ hFree R L hm hb i).points : Type u) :=
  (inclPoint S root hConn b₀ hFree R L hm hb i).trans
    (pointRename S root hConn (sz i) (C i).tag (C i).parent hFree L
      (hm₁ i) (hb₁ i) (C i).startBound)

def tagCode (i : K) :
    VariableSourceFrame.Tags S root hConn b₀ i ≃ ((packet S root hConn b₀ hFree R L hm hb i).tags : Type u) :=
  (inclTag S root hConn b₀ hFree R L hm hb i).trans
    (tagRename S root hConn (sz i) (C i).tag (C i).parent hFree L
      (hm₁ i) (hb₁ i) (C i).startBound)

include hFree R L hm hb in
theorem port_code (i : K) (x : VariableSourceFrame.Points S root hConn b₀ i)
    (he : VariableSourceFrame.External S root hConn b₀ i x.val) :
    pointCode S root hConn b₀ hFree R L hm hb i x = (packet S root hConn b₀ hFree R L hm hb i).parent := by
  have hX : x.val = (C i).parent := by
    rcases (C i).parentCell with ⟨h,_,_⟩|⟨hi,_,_⟩
    · unfold VariableSourceFrame.External at he
      rw [h] at he
      exact (root_no_predecessor S root hConn hFree ⟨_,he⟩).elim
    · unfold VariableSourceFrame.External at he
      rw [hi] at he
      exact Sum.inl.inj ((Q).unique he (C i).hP)
  apply congrArg (pointRename S root hConn (sz i) (C i).tag (C i).parent hFree L
    (hm₁ i) (hb₁ i) (C i).startBound)
  exact Subtype.ext hX

include hFree R L hm hb in
theorem packet_last_exit (i j : K) (x : (F).Owned j)
    (hu : (F).up i = some ⟨j,x⟩) :
    ∃ he : sz i < κ,
      (packet S root hConn b₀ hFree R L hm hb j).exit
        (pointCode S root hConn b₀ hFree R L hm hb j x.val) =
      some (DegreeCode.encode κ (sz i) he) := by
  have he := VariableSourceFrame.up_external S root hConn b₀ hu
  have hI : i.val ≠ .inl root := by
    intro hi
    unfold VariableSourceFrame.External at he
    rw [hi] at he
    exact root_no_predecessor S root hConn hFree ⟨_,he⟩
  rcases (C i).parentCell.resolve_left (fun h => hI h.1) with ⟨hi,hD,hB⟩
  have hX : x.val.val = (C i).parent := by
    unfold VariableSourceFrame.External at he
    rw [hi] at he
    exact Sum.inl.inj ((Q).unique he (C i).hP)
  have hJ : sz j = (st (.inl x.val.val)).scale := by
    have hk := (VariableSourceFrame.owns_iff S root hConn b₀ j x.val).mp x.property
    exact (congrArg Cell.scale ((key_eq_cell S root hConn b₀).mp hk)).symm
  have hOrd : sz j ≤ q x.val.val := hJ.trans_le ((congrArg (fun z => (st (.inl z)).scale) hX).trans_le
    (hB.trans (hD.trans_le ((congrArg q hX).symm.le))))
  have hp : x.val.val ≠ (C j).parent := by
    intro h
    have hH := (C j).parentBelow
    rcases (C j).parentCell with ⟨hj,heq,_⟩|⟨hj,hW,_⟩
    · have hq := child_weight_below_degree S root hConn (fun {_ _ _ _} a d =>
        InternalSparse.tag_unique S hFree a.ne (S.supported a).1 (S.supported a).2
          (S.supported d).1 (S.supported d).2) root
      rw [h,heq] at hOrd
      exact (Cardinal.one_lt_aleph0.trans_le (hb₁ j)).not_ge (hOrd.trans (hq.trans_eq R.degree))
    · have hExt : VariableSourceFrame.External S root hConn b₀ j x.val.val := by
        unfold VariableSourceFrame.External
        rw [hj,h]
        exact (C j).hP
      exact x.property (((VariableSourceFrame.slot_iff S root hConn b₀ j x.val).mpr hExt).symm)
  have hSmall : sz i < κ := (hD.trans_lt ((congrArg q hX).symm.trans_lt
    (child_weight_below_degree S root hConn (fun {_ _ _ _} a d =>
      InternalSparse.tag_unique S hFree a.ne (S.supported a).1 (S.supported a).2
        (S.supported d).1 (S.supported d).2) x.val.val |>.trans_lt (L.valency_lt x.val.val))))
  refine ⟨hSmall,?_⟩
  let z := inclPoint S root hConn b₀ hFree R L hm hb j x.val
  change (packet S root hConn b₀ hFree R L hm hb j).exit
    (pointRename S root hConn (sz j) (C j).tag (C j).parent hFree L
      (hm₁ j) (hb₁ j) (C j).startBound z) = _
  rw [show (packet S root hConn b₀ hFree R L hm hb j).exit
    (pointRename S root hConn (sz j) (C j).tag (C j).parent hFree L
      (hm₁ j) (hb₁ j) (C j).startBound z) =
      label S root hConn (sz j) (C j).tag (C j).parent hFree L z from
    actual_exit S root hConn (sz j) (C j).tag (C j).parent (C j).hP hFree L
      (hm₁ j) (hb₁ j) (C j).startBound (C j).parentBelow z]
  have hz : z.val ≠ (C j).parent ∧ sz j ≤ q z.val := ⟨hp,hOrd⟩
  unfold label
  rw [dite_eq_left hz]
  have hEq : q z.val = sz i := (congrArg q hX).trans hD.symm
  apply congrArg some
  apply DegreeCode.value_injective
  simp [hEq]


/-- Scale coding changes only the index of the dependent packet type. -/
def scalePacket (i : K) : Packet P κ m (scale S root hConn b₀ hFree L hκ i).value :=
  (DegreeCode.value_encode κ (sz i) _).symm ▸ packet S root hConn b₀ hFree R L hm hb i

def transportPoint {a c : Cardinal.{u}} {A : Packet P κ m a} (h : a = c) :
    (A.points : Type u) ≃ ((h ▸ A).points : Type u) := by
  subst c
  exact Equiv.refl _

theorem transportPoint_exit {a c : Cardinal.{u}} {A : Packet P κ m a}
    (h : a = c) (x : A.points) :
    (h ▸ A : Packet P κ m c).exit (transportPoint h x) = A.exit x := by
  subst c
  rfl

theorem transported_initial_size {a c : Cardinal.{u}} {A : Packet P κ m a}
    (h : a = c) :
    Cardinal.mk ((h ▸ A : Packet P κ m c).sys.members (h ▸ A : Packet P κ m c).first) =
      Cardinal.mk (A.sys.members A.first) := by
  subst c
  rfl

def finalPoint (i : K) :
    VariableSourceFrame.Points S root hConn b₀ i ≃
      ((scalePacket S root hConn b₀ hFree R L hm hb hκ i).points : Type u) :=
  (pointCode S root hConn b₀ hFree R L hm hb i).trans
    (transportPoint (DegreeCode.value_encode κ (sz i) _).symm)

abbrev FinalPts (i : K) : Type u :=
  (scalePacket S root hConn b₀ hFree R L hm hb hκ i).points

def targetPoint (a : (F).Points) : Σ j : K, FinalPts S root hConn b₀ hFree R L hm hb hκ j :=
  @Sigma.mk K (FinalPts S root hConn b₀ hFree R L hm hb hκ) a.1
    ((finalPoint S root hConn b₀ hFree R L hm hb hκ a.1).toFun a.2.val)

def up (i : K) :
    Option (Σ j : K, FinalPts S root hConn b₀ hFree R L hm hb hκ j) :=
  Option.map (targetPoint S root hConn b₀ hFree R L hm hb hκ) (VariableSourceFrame.up S root hConn b₀ i)

include hFree R L hm hb in
theorem packet_first_of_start (i : K) (hu : (F).up i = none) :
    Cardinal.mk ((packet S root hConn b₀ hFree R L hm hb i).sys.members
      (packet S root hConn b₀ hFree R L hm hb i).first) = 2 := by
  have hi : i.val = .inl root := by
    by_contra hn
    obtain ⟨x,t,he,hP,_,_⟩ := parent_of_nonroot_key S root hConn b₀ hFree i hn
    have he' : VariableSourceFrame.External S root hConn b₀ i x := by
      unfold VariableSourceFrame.External
      rwa [he]
    have hh := VariableSourceFrame.up_pick S root hConn b₀ he'
    rw [show VariableSourceFrame.up S root hConn b₀ i = none from hu] at hh
    cases hh
  obtain ⟨_,_,ht⟩ := (C i).parentCell.resolve_right (fun h => by
    have hh := h.1
    rw [hi] at hh
    cases hh)
  let a : OpenTags S root hConn (sz i) (C i).tag :=
    ⟨(C i).tag,Relation.ReflTransGen.refl⟩
  let U := openSystem S root hConn (sz i) (C i).tag (C i).parent
  let e := pointRename S root hConn (sz i) (C i).tag (C i).parent hFree L
    (hm₁ i) (hb₁ i) (C i).startBound
  let t := tagRename S root hConn (sz i) (C i).tag (C i).parent hFree L
    (hm₁ i) (hb₁ i) (C i).startBound
  change Cardinal.mk ((Relabel.system U e t).members (t a)) = 2
  calc
    _ = Cardinal.mk (U.members a) := (Cardinal.mk_congr (Relabel.memberEquiv U e t a)).symm
    _ = Cardinal.mk ((U.piece a).support) := congrArg (fun X : Set _ => Cardinal.mk X)
        (cone_clear S root hConn (sz i) (C i).tag (C i).parent (C i).hP hFree L a)
    _ = Cardinal.mk ((S.piece a.val).support) :=
      Cardinal.mk_congr (coneSupportIso S root hConn (sz i) (C i).tag (C i).parent
        (C i).hP hFree L a).toEquiv
    _ = 2 := by rw [← L.clears a.val,show a.val = R.first from ht,R.size]

set_option maxHeartbeats 1600000 in
def demand : Demand P κ m where
  Index := K
  scale := scale S root hConn b₀ hFree L hκ
  pkt := scalePacket S root hConn b₀ hFree R L hm hb hκ
  up := up S root hConn b₀ hFree R L hm hb hκ
  rank := (F).index
  proper := by
    intro i j y he
    unfold up at he
    cases h : VariableSourceFrame.up S root hConn b₀ i with
    | none => rw [h] at he; cases he
    | some x =>
      rcases x with ⟨k,w⟩
      rw [h] at he
      have hk : k = j := congrArg Sigma.fst (Option.some.inj he)
      exact hk ▸ (F).proper h
  tie := by
    intro i j y he
    unfold up at he
    cases hu : VariableSourceFrame.up S root hConn b₀ i with
    | none => rw [hu] at he; cases he
    | some x =>
      rcases x with ⟨k,w⟩
      rw [hu] at he
      have hall := Option.some.inj he
      cases hall
      have hh := (packet_last_exit S root hConn b₀ hFree R L hm hb i k w hu).choose_spec
      exact (transportPoint_exit (DegreeCode.value_encode κ (sz k) _).symm
        (pointCode S root hConn b₀ hFree R L hm hb k w.val)).trans hh
  startBridge := by
    intro i he
    unfold up at he
    cases hu : VariableSourceFrame.up S root hConn b₀ i with
    | none =>
      exact (transported_initial_size (A:=packet S root hConn b₀ hFree R L hm hb i)
        (DegreeCode.value_encode κ (sz i) _).symm).trans
        (packet_first_of_start S root hConn b₀ hFree R L hm hb i hu)
    | some x => rw [hu] at he; cases he

#print axioms demand

#print axioms packet_last_exit
end
end IU.Root.BlockIncidence.VariableSourcePacket
