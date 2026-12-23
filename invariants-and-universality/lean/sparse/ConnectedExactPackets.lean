module
public import SourceAdmissibilityExact
public import AcceptedReceiverGraftExact
public import PacketReadbackExact
public import CodedPacketForestExact

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.PacketJoin
open PacketCut PacketSource FrameSource PacketSemantic PacketEncode PacketDecode PacketRay PacketReceiver
noncomputable section

variable {V B W : Type u} {S : System V B} {root : V} {hConn : S.incidence.Preconnected}
variable (N : Numbering S root hConn)
variable (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y)
variable {H : SimpleGraph W}

abbrev CodeG := PacketEncode.graph (frame N hNZ)

variable (f : CodeG N hNZ →g H)

def sourceZero : Key S root hConn := keyOf S root hConn (.inl root)

def imageStart (i : Key S root hConn) : W := f (.inl (stem (frame N hNZ) i 0))

def imageParent (i : Key S root hConn) : Option W :=
  ((parent (frame N hNZ) (stem (frame N hNZ) i 0)).map Sum.inl).map f

def imageGate (e : ExitGate N) : W := f (.inl (gate (frame N hNZ) e))

def targetStart : W := imageStart N hNZ f (sourceZero : Key S root hConn)

theorem no_up_is_sourceZero (hFree : CycleFree S.incidence) {i : Key S root hConn}
    (h : up N i = none) : i = sourceZero := by
  rcases exact_packet_starts S root hConn hFree i.property with he|⟨x,b,hi,hx,_⟩
  · apply Subtype.ext
    change i.val = first (cut S root hConn) (.inl root)
    rw [← he]
    exact i.property.symm
  · have hh : External S root hConn i x := by
      unfold External
      rw [hi]
      exact hx
    have hp := up_for_external N hh
    rw [h] at hp
    cases hp

def word (i : Key S root hConn) : List (ℕ × W) := by
  exact match h : up N i with
  | none => []
  | some e => (e.2.val,imageStart N hNZ f i) :: word e.1
termination_by stageRank i
decreasing_by exact up_earlier N h

theorem imageParent_none {i : Key S root hConn} (h : up N i = none) :
    imageParent N hNZ f i = none := by
  unfold imageParent
  change (((((frame N hNZ).up i).map (gate (frame N hNZ))).map Sum.inl).map f) = none
  change (((up N i).map (gate (frame N hNZ))).map Sum.inl).map f = none
  rw [h]
  rfl

theorem imageParent_some {i : Key S root hConn} {e : ExitGate N} (h : up N i = some e) :
    imageParent N hNZ f i = some (imageGate N hNZ f e) := by
  unfold imageParent imageGate
  change (((up N i).map (gate (frame N hNZ))).map Sum.inl).map f = _
  rw [h]
  rfl

variable (hf : Function.Injective f) (hv : PreservesValency (CodeG N hNZ) H f)
variable (hFree : CycleFree S.incidence) (hN : ∀ b, OrdinaryBlocks.Nonseparable (S.piece b))

include hf hv hFree hN in
theorem image_run (i : Key S root hConn) :
    ∃ b : Accepted admissible.{u} H (imageStart N hNZ f i) (imageParent N hNZ f i),
      run admissible H _ _ = some b ∧ b.body = packet N i ∧
      (∀ n, b.raw.point n = f (.inl (stem (frame N hNZ) i n))) ∧
      (∀ n, b.raw.exits n = (exitAt (frame N hNZ) i n).map f) := by
  obtain ⟨b,hb,hBody,hPt,hExit⟩ := run_exact_image
    (frame_accepted_start N hNZ admissible (fun i => ⟨sourcePresentation N hFree hN i⟩) i) f hf hv
  exact ⟨b,hb,hBody,hPt,fun n => (hExit n).trans
    (congrArg (Option.map f) (ray_exits (frame N hNZ) i n))⟩

include hf hv hFree hN in
theorem follow_word (i : Key S root hConn) :
    follow H (targetStart N hNZ f) (word N hNZ f i) =
      atStart H (imageStart N hNZ f i) (imageParent N hNZ f i) := by
  classical
  cases h : up N i with
  | none =>
    have hei := no_up_is_sourceZero N hFree h
    rw [word,h]
    change atStart H (targetStart N hNZ f) none = _
    rw [imageParent_none N hNZ f h,hei]
    rfl
  | some e =>
    rw [word,h,follow,follow_word e.1]
    obtain ⟨b,hb,_,hp,he⟩ := image_run N hNZ f hf hv hFree hN e.1
    have hAt : atStart H (imageStart N hNZ f e.1) (imageParent N hNZ f e.1) =
        some (State.mk _ _ b) := by unfold atStart; rw [hb]; rfl
    rw [hAt]
    change next H (State.mk _ _ b) (e.2.val,imageStart N hNZ f i) =
      atStart H (imageStart N hNZ f i) (imageParent N hNZ f i)
    have hExit : b.raw.exits e.2.val = some (imageGate N hNZ f e) := by
      rw [he]
      unfold imageGate
      have hG : exitAt (frame N hNZ) e.1 e.2.val = some (.inl (gate (frame N hNZ) e)) :=
        (exitAt_some (frame N hNZ)).mpr ⟨e.2.property, rfl⟩
      rw [hG]
      rfl
    have hEdge : H.Adj (imageGate N hNZ f e) (imageStart N hNZ f i) := by
      apply f.map_adj
      change (coreGraph (frame N hNZ)).Adj (gate (frame N hNZ) e) (stem (frame N hNZ) i 0)
      apply Or.inl
      change (up N i).map (gate (frame N hNZ)) = some (gate (frame N hNZ) e)
      rw [h]
      rfl
    have hNe : imageStart N hNZ f i ≠ b.raw.point e.2.val := by
      rw [hp]
      intro he
      have he' := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj (hf he)))
      have hR := up_earlier N h
      exact hR.ne (congrArg stageRank he'.1.symm)
    have hr : imageParent N hNZ f i = some (imageGate N hNZ f e) := imageParent_some N hNZ f h
    rw [hr]
    unfold next
    rw [hExit]
    change (if H.Adj (imageGate N hNZ f e) (imageStart N hNZ f i) ∧
      imageStart N hNZ f i ≠ b.raw.point e.2.val then _ else none) = _
    rw [ite_eq_left ⟨hEdge,hNe⟩]
termination_by stageRank i
decreasing_by exact up_earlier N h

#print axioms image_run
#print axioms follow_word

end
end IU.Root.BlockIncidence.PacketJoin

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
namespace IU.Root.BlockIncidence.PacketReceiver
open PacketSemantic PacketDecode PacketRay PacketGraft PacketExit PacketDictionary
noncomputable section

variable {W : Type u} (H : SimpleGraph W) (r : W)

abbrev R := receiverGraft H r

def IsExit (x : (R H r).Points) : Prop :=
  ∃ n, (n,x.2.val) ∈ (present H x.1).exits

def exitVertex (x : (R H r).Points) (h : IsExit H r x) : W := by
  let n := h.choose
  have he : ∃ j, (n,j) ∈ (state H x.1).accepted.body.numberedExit := by
    refine ⟨(present H x.1).point x.2.val,?_⟩
    have hm := (named_exit (present H x.1).S (present H x.1).point (present H x.1).tag
      (present H x.1).port (present H x.1).exits n x.2.val).mpr h.choose_spec
    rw [(present H x.1).name_eq] at hm
    exact hm
  exact ((state H x.1).accepted.raw.exits n).get (((state H x.1).accepted.exits_eq n).mpr he)

theorem exitVertex_exact (x : (R H r).Points) (h : IsExit H r x) {n : ℕ}
    (he : (n,x.2.val) ∈ (present H x.1).exits) :
    (state H x.1).accepted.raw.exits n = some (exitVertex H r x h) := by
  have heq := (present H x.1).exits_unique x.2.val he h.choose_spec
  subst n
  exact (Option.some_get _).symm

theorem exitVertex_high (x : (R H r).Points) (h : IsExit H r x) :
    ℵ₀ < valency H (exitVertex H r x h) :=
  (((state H x.1).accepted.raw.marker h.choose).exit_read _).mp
    (exitVertex_exact H r x h h.choose_spec) |>.2

abbrev ChildAt (x : (R H r).Points) :=
  {a : Address H r // parentOwner H r a = some x}

theorem child_shape {x : (R H r).Points} (a : ChildAt H r x) :
    ∃ (n : ℕ) (y : W), a.val.val = (n,y) :: x.1.val ∧
      (n,x.2.val) ∈ (present H x.1).exits ∧
      ∃ t, (state H x.1).accepted.raw.exits n = some t ∧ H.Adj t y := by
  rcases a with ⟨⟨l,hl⟩,ha⟩
  cases l with
  | nil => cases ha
  | cons k l =>
    let a : Address H r := ⟨l,child_parent_exists H hl⟩
    obtain ⟨z,hz,hOwner,hExit⟩ := parentOwner_shape H hl
    have he : (⟨a,⟨z,hz⟩⟩ : (R H r).Points) = x := Option.some.inj (hOwner.symm.trans ha)
    obtain ⟨t,ht,hAdj,_,_,_⟩ := exit_of_child H hl
    subst x
    exact ⟨k.1,k.2,rfl,hExit,t,ht,hAdj⟩

theorem no_child_off_exit {x : (R H r).Points} (h : ¬IsExit H r x) :
    ∀ a, parentOwner H r a ≠ some x := by
  intro a ha
  obtain ⟨n,_,_,hn,_⟩ := child_shape H r (⟨a,ha⟩ : ChildAt H r x)
  exact h ⟨n,hn⟩

def childNeighbor {x : (R H r).Points} (h : IsExit H r x) (a : ChildAt H r x) :
    H.neighborSet (exitVertex H r x h) := by
  let hd := child_shape H r a
  let n := hd.choose
  let y := hd.choose_spec.choose
  have hh := hd.choose_spec.choose_spec
  refine ⟨y,?_⟩
  obtain ⟨t,ht,hEdge⟩ := hh.2.2
  have ht' := Option.some.inj (ht.symm.trans (exitVertex_exact H r x h hh.2.1))
  exact ht' ▸ hEdge

theorem childNeighbor_val {x : (R H r).Points} (h : IsExit H r x) (a : ChildAt H r x) :
    a.val.val = (h.choose,(childNeighbor H r h a).val) :: x.1.val := by
  classical
  let hd := child_shape H r a
  have hh := hd.choose_spec.choose_spec
  have hName := (present H x.1).exits_unique x.2.val hh.2.1 h.choose_spec
  exact hh.1.trans (congrArg (fun n => (n,hd.choose_spec.choose) :: x.1.val) hName)

theorem childNeighbor_inj {x : (R H r).Points} (h : IsExit H r x) :
    Function.Injective (childNeighbor H r h) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  rw [childNeighbor_val H r h a,childNeighbor_val H r h b,he]

abbrev Slot (x : (R H r).Points) :=
  {a : Address H r // a = x.1 ∨ parentOwner H r a = some x}

theorem slot_count {x : (R H r).Points} (h : IsExit H r x) :
    Cardinal.mk (Slot H r x) ≤ valency H (exitVertex H r x h) := by
  classical
  let f (a : Slot H r x) : Option (ChildAt H r x) :=
    if ha : a.val = x.1 then none else some ⟨a.val,a.property.resolve_left ha⟩
  have hIn : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    by_cases ha : a.val = x.1 <;> by_cases hb : b.val = x.1
    · exact ha.trans hb.symm
    · simp [f,ha,hb] at he
    · simp [f,ha,hb] at he
    · simpa [f,ha,hb] using he
  have hChild := Cardinal.mk_le_of_injective (childNeighbor_inj H r h)
  apply (Cardinal.mk_le_of_injective hIn).trans
  rw [Cardinal.mk_option]
  exact (add_le_add_left hChild 1).trans_eq (Cardinal.add_one_eq (exitVertex_high H r x h).le)

theorem bare_degree_le_slots (x : (R H r).Points) :
    valency (R H r).gluedSystem.graph x ≤
      Cardinal.mk (Σ a : Slot H r x, (present H a.val).X) := by
  classical
  have choices (y : (R H r).gluedSystem.graph.neighborSet x) :
      ∃ (a : Slot H r x) (u : (present H a.val).X),
        (R H r).point a.val u = y.val := by
    obtain ⟨⟨a,b⟩,hb⟩ := iSup_adj.mp y.property
    change ((((R H r).localSys a).piece b).map ((R H r).pointIn a)).Adj x y.val at hb
    obtain ⟨u,v,_,hu,hv⟩ := (SimpleGraph.map_adj ((R H r).pointIn a) _ _ _).mp hb
    have ha : a = x.1 ∨ parentOwner H r a = some x := by
      by_cases he : a = x.1
      · exact Or.inl he
      · rcases x with ⟨j,z⟩
        exact Or.inr ((R H r).foreign_point_requires_up he hu)
    exact ⟨⟨a,ha⟩,v,hv⟩
  choose a u hu using choices
  let f (y : (R H r).gluedSystem.graph.neighborSet x) :
      Σ a : Slot H r x, (present H a.val).X := ⟨a y,u y⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro y z h
  apply Subtype.ext
  exact (hu y).symm.trans ((congrArg
    (fun p : Σ a : Slot H r x, (present H a.val).X => (R H r).point p.1.val p.2) h).trans (hu z))

theorem raw_exit_degree_le (x : (R H r).Points) (h : IsExit H r x) :
    valency (R H r).gluedSystem.graph x ≤ valency H (exitVertex H r x h) := by
  let w := valency H (exitVertex H r x h)
  have hInf : ℵ₀ ≤ w := (exitVertex_high H r x h).le
  have hSlots : Cardinal.mk (Slot H r x) ≤ w := slot_count H r h
  have hPoint (i : Slot H r x) : Cardinal.mk (present H i.val).X ≤ w :=
    (pt_countable (present H i.val)).trans hInf
  have hSum : Cardinal.mk (Σ i : Slot H r x, (present H i.val).X) ≤ w := by
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : Slot H r x => w) := Cardinal.sum_le_sum _ _ hPoint
      _ = Cardinal.mk (Slot H r x) * w := Cardinal.sum_const' _ _
      _ ≤ w * w := mul_le_mul' hSlots le_rfl
      _ = w := Cardinal.mul_eq_self hInf
  exact (bare_degree_le_slots H r x).trans hSum

theorem nonexit_star (x : (R H r).Points) (h : ¬IsExit H r x) :
    FillsStar (present H x.1).S.graph (R H r).gluedSystem.graph
      ((R H r).pointIn x.1) x.2.val :=
  (R H r).closed_owned_star x.2 (no_child_off_exit H r h)

#print axioms childNeighbor_inj
#print axioms raw_exit_degree_le
#print axioms nonexit_star

end
end IU.Root.BlockIncidence.PacketReceiver

@[expose] public section
open scoped Cardinal
open SimpleGraph
namespace IU.Root.BlockIncidence.PacketJoin
open PacketCut PacketSource FrameSource CountablePackets
noncomputable section

variable {V B : Type u} {S : System V B} {root : V} {hConn : S.incidence.Preconnected}

def incoming (x : V) : Option B := by
  classical
  exact if h : ∃ b, (full S root hConn).R (.inr b) (.inl x) then some h.choose else none

theorem actual_parent_iff {x : V} {b : B} :
    some b = incoming (S := S) (root := root) (hConn := hConn) x ↔
      (full S root hConn).R (.inr b) (.inl x) := by
  classical
  unfold incoming
  by_cases h : ∃ b, (full S root hConn).R (.inr b) (.inl x)
  · rw [dite_eq_left h]
    constructor
    · intro he
      exact (Option.some.inj he).symm ▸ h.choose_spec
    · intro hb
      exact congrArg some (Sum.inr.inj ((full S root hConn).unique hb h.choose_spec))
  · rw [dite_eq_right h]
    constructor
    · intro he
      cases he
    · exact fun hb => (h ⟨_,hb⟩).elim

theorem actual_child_iff (hFree : CycleFree S.incidence) {b : B} {x : V}
    (hx : x ∈ S.members b) :
    some b ≠ incoming (S := S) (root := root) (hConn := hConn) x ↔
      (full S root hConn).R (.inl x) (.inr b) := by
  constructor
  · intro h
    rcases full_root_edge_direction S.incidence (.inl root) hConn hFree (S.pointPiece hx) with h'|h'
    · exact h'
    · exact (h (actual_parent_iff.mpr h')).elim
  · intro h he
    exact (lt_asymm ((full S root hConn).raises h)
      ((full S root hConn).raises (actual_parent_iff.mp he)))

def source_out_equiv (hFree : CycleFree S.incidence) (x : V) :
    Outgoing S (incoming (S := S) (root := root) (hConn := hConn)) x ≃
      (Σ b : ChildTag S root hConn x, (S.piece b.val).neighborSet x) where
  toFun p := ⟨⟨p.val.1,(actual_child_iff hFree (S.supported p.val.2.property).1).mp p.property⟩,p.val.2⟩
  invFun p := ⟨⟨p.1.val,p.2⟩,(actual_child_iff hFree (S.supported p.2.property).1).mpr p.1.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem source_exact_high (hFree : CycleFree S.incidence) (hCount : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀)
    {x : V} (hx : ℵ₀ < childWeight S root hConn x) :
    valency S.graph x = childWeight S root hConn x := by
  have hEq : outgoingWeight S (incoming (S := S) (root := root) (hConn := hConn)) x =
      childWeight S root hConn x := Cardinal.mk_congr (source_out_equiv hFree x)
  exact (actual_degree_of_high_outgoing S hFree hCount _ (hEq.symm ▸ hx)).trans hEq

#print axioms source_out_equiv
#print axioms source_exact_high

end
end IU.Root.BlockIncidence.PacketJoin

@[expose] public section
open scoped Cardinal
open SimpleGraph
namespace IU.Root.BlockIncidence.PacketJoin
open PacketCut PacketSource FrameSource PacketSemantic PacketEncode PacketDecode PacketRay PacketReceiver PacketGraft CountablePackets
noncomputable section

variable {V B W : Type u} {S : System V B} {root : V} {hConn : S.incidence.Preconnected}
variable (N : Numbering S root hConn)
variable (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y)
variable {H : SimpleGraph W} (f : CodeG N hNZ →g H)
variable (hf : Function.Injective f) (hv : PreservesValency (CodeG N hNZ) H f)
variable (hFree : CycleFree S.incidence) (hN : ∀ b, OrdinaryBlocks.Nonseparable (S.piece b))

def addr (i : Key S root hConn) : Address H (targetStart N hNZ f) :=
  ⟨word N hNZ f i,by
    rw [follow_word N hNZ f hf hv hFree hN]
    obtain ⟨b,hb,_⟩ := image_run N hNZ f hf hv hFree hN i
    unfold atStart
    rw [hb]
    exact Option.some_ne_none _⟩

local notation "addr'" => addr N hNZ f hf hv hFree hN
local notation "rg" => receiverGraft H (targetStart N hNZ f)

theorem addr_state (i : Key S root hConn) :
    ∃ b : Accepted admissible H (imageStart N hNZ f i) (imageParent N hNZ f i),
      state H (addr' i) = State.mk _ _ b ∧ b.body = packet N i ∧
      (∀ n, b.raw.point n = f (.inl (stem (frame N hNZ) i n))) ∧
      (∀ n, b.raw.exits n = (exitAt (frame N hNZ) i n).map f) := by
  obtain ⟨b,hb,hP,hPt,hExit⟩ := image_run N hNZ f hf hv hFree hN i
  have h := follow_state H (addr' i)
  change follow H (targetStart N hNZ f) (word N hNZ f i) = _ at h
  rw [follow_word N hNZ f hf hv hFree hN,atStart,hb] at h
  exact ⟨b,(Option.some.inj h).symm,hP,hPt,hExit⟩

theorem addr_root_name (i : Key S root hConn) :
    (state H (addr' i)).root = imageStart N hNZ f i :=
  congrArg State.root (addr_state N hNZ f hf hv hFree hN i).choose_spec.1

theorem addr_inj : Function.Injective addr' := by
  intro i j h
  have hei := congrArg (fun a => (state H a).root) h
  rw [addr_root_name N hNZ f hf hv hFree hN,addr_root_name N hNZ f hf hv hFree hN] at hei
  have h' := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj (hf hei)))
  exact h'.1

theorem addr_body (i : Key S root hConn) :
    (state H (addr' i)).accepted.body = packet N i := by
  obtain ⟨b,hb,hb',_⟩ := addr_state N hNZ f hf hv hFree hN i
  rw [hb]
  exact hb'

theorem addr_read_exit (i : Key S root hConn) (n : ℕ) :
    (state H (addr' i)).accepted.raw.exits n = (exitAt (frame N hNZ) i n).map f := by
  obtain ⟨b,hb,_,_,he⟩ := addr_state N hNZ f hf hv hFree hN i
  rw [hb]
  exact he n

def rebase {P Q : PacketDictionary.Packet} (e : P = Q) (a : Presentation.{u} P) : Presentation.{u} Q where
  X := a.X
  B := a.B
  S := a.S
  point := a.point
  tag := a.tag
  port := a.port
  root := a.root
  exits := a.exits
  name_eq := a.name_eq.trans e
  conn := a.conn
  free := a.free
  nonsep := a.nonsep
  root_port := a.root_port
  port_block := a.port_block
  exits_at := a.exits_at
  exits_unique := a.exits_unique
  exits_owned := a.exits_owned

def rebased (i : Key S root hConn) :
    Presentation.{u} (state H (addr' i)).accepted.body :=
  rebase (addr_body N hNZ f hf hv hFree hN i).symm (sourcePresentation N hFree hN i)

def matchPoint (i : Key S root hConn) :
    points S root hConn i ≃ (present H (addr' i)).X :=
  pointEquiv (rebased N hNZ f hf hv hFree hN i) (present H (addr' i))

def matchTag (i : Key S root hConn) :
    Tags S root hConn i ≃ (present H (addr' i)).B :=
  tagEquiv (rebased N hNZ f hf hv hFree hN i) (present H (addr' i))

local notation "mpoint" => matchPoint N hNZ f hf hv hFree hN
local notation "mtag" => matchTag N hNZ f hf hv hFree hN

theorem matched_port_iff (i : Key S root hConn) (x : points S root hConn i) :
    (present H (addr' i)).port = some (mpoint i x) ↔ External S root hConn i x.val := by
  rw [← actual_port_matches (rebased N hNZ f hf hv hFree hN i) (present H (addr' i))]
  exact (show Option.map (mpoint i) (port i) = Option.map (mpoint i) (some x) ↔ _ from
    ⟨fun h => port_eq_iff.mp (Option.map_injective (mpoint i).injective h),
      fun h => congrArg (Option.map (mpoint i)) (port_eq_iff.mpr h)⟩)

def ownerImage (x : V) : (rg).Points :=
  let i := keyOf S root hConn (.inl x)
  let a : points S root hConn i := ⟨x,Or.inl rfl⟩
  ⟨addr' i,⟨mpoint i a,fun he => by
    have h := (matched_port_iff N hNZ f hf hv hFree hN i a).mp he.symm
    exact lt_irrefl _ (external_earlier S root hConn i h)⟩⟩

theorem ownerImage_inj : Function.Injective (ownerImage N hNZ f hf hv hFree hN) := by
  intro x y h
  have aEq := congrArg Sigma.fst h
  have hKey := addr_inj N hNZ f hf hv hFree hN aEq
  have unpack {i j : Key S root hConn} (hij : i = j) (p : points S root hConn i)
      (q : points S root hConn j) (h : (⟨addr' i,mpoint i p⟩ :
      Σ a : Address H (targetStart N hNZ f), (present H a).X) = ⟨addr' j,mpoint j q⟩) :
      p.val = q.val := by
    subst j
    exact congrArg Subtype.val ((mpoint i).injective (eq_of_heq (Sigma.mk.inj h).2))
  have hh := congrArg (fun p : (rg).Points => (⟨p.1,p.2.val⟩ :
    Σ a : Address H (targetStart N hNZ f), (present H a).X)) h
  exact unpack hKey ⟨x,Or.inl rfl⟩ ⟨y,Or.inl rfl⟩ hh

theorem matched_external_owner (i : Key S root hConn) {x : V}
    (hx : External S root hConn i x) :
    parentOwner H (targetStart N hNZ f) (addr' i) =
      some (ownerImage N hNZ f hf hv hFree hN x) := by
  classical
  let j := keyOf S root hConn (.inl x)
  let e := gateFor N x (external_is_high S root hConn i hx)
  have hUp := up_for_external N hx
  have hw : word N hNZ f i = (e.2.val,imageStart N hNZ f i) :: word N hNZ f j := by
    rw [word,hUp]
    rfl
  have hAdr (a : Address H (targetStart N hNZ f)) :
      a.val = (e.2.val,imageStart N hNZ f i) :: (addr' j).val → a = addr' i :=
    fun h => Subtype.ext (h.trans hw.symm)
  have hDef : follow H (targetStart N hNZ f) ((e.2.val,imageStart N hNZ f i) :: (addr' j).val) ≠ none :=
    hw ▸ (addr' i).property
  obtain ⟨z,hz,hPar,hEx⟩ := parentOwner_shape H hDef
  let a : Address H (targetStart N hNZ f) := ⟨_,hDef⟩
  have hEqA : a = addr' i := hAdr a rfl
  let p : points S root hConn j := ⟨x,Or.inl rfl⟩
  have hP : (e.2.val,p) ∈ namedExit N j := ⟨⟨x,rfl,external_is_high S root hConn i hx⟩,rfl,rfl⟩
  have hTrue : (e.2.val,mpoint j p) ∈ (present H (addr' j)).exits :=
    (actual_exit_matches (rebased N hNZ f hf hv hFree hN j) (present H (addr' j)) _ _).mpr hP
  have hZ : z = mpoint j p := (present H (addr' j)).exits_at _ hEx hTrue
  change parentOwner H (targetStart N hNZ f) a = _ at hPar
  rw [hEqA] at hPar
  have hSame : (⟨addr' j,⟨z,hz⟩⟩ : (rg).Points) = ownerImage N hNZ f hf hv hFree hN x := by
    unfold ownerImage
    dsimp
    cases hZ
    rfl
  exact hPar.trans (congrArg some hSame)

theorem point_for_local (i : Key S root hConn) (x : points S root hConn i) :
    (rg).point (addr' i) (mpoint i x) = ownerImage N hNZ f hf hv hFree hN x.val := by
  rcases x with ⟨x,hx⟩
  rcases hx with hx|hx
  · have hki : keyOf S root hConn (.inl x) = i := Subtype.ext hx
    subst i
    exact (rg).point_owned ((ownerImage N hNZ f hf hv hFree hN x).2)
  · have hPort := (matched_port_iff N hNZ f hf hv hFree hN i ⟨x,Or.inr hx⟩).mpr hx
    have hp := (rg).point_external hPort.symm
    exact Option.some.inj (hp.symm.trans (matched_external_owner N hNZ f hf hv hFree hN i hx))


def tagImage (b : B) : (Address H (targetStart N hNZ f)) × ℕ :=
  let i := keyOf S root hConn (.inr b)
  ⟨addr' i,(present H (addr' i)).tag (mtag i ⟨b,rfl⟩)⟩

def actualTagImage (b : B) : PacketGraft.Graft.Tags (B := fun a : Address H (targetStart N hNZ f) =>
    (present H a).B) :=
  let i := keyOf S root hConn (.inr b)
  ⟨addr' i,mtag i ⟨b,rfl⟩⟩

theorem actualTagImage_inj : Function.Injective (actualTagImage N hNZ f hf hv hFree hN) := by
  intro b c he
  have h1 := addr_inj N hNZ f hf hv hFree hN (congrArg Sigma.fst he)
  have aux {i j : Key S root hConn} (hij : i = j) (b : Tags S root hConn i)
      (c : Tags S root hConn j)
      (h : (⟨addr' i,mtag i b⟩ : Σ a : Address H (targetStart N hNZ f), (present H a).B) =
        ⟨addr' j,mtag j c⟩) : b.val = c.val := by
    subst j
    exact congrArg Subtype.val ((mtag i).injective (eq_of_heq (Sigma.mk.inj h).2))
  exact aux h1 ⟨b,rfl⟩ ⟨c,rfl⟩ he

theorem mapped_member_iff (b : B) {x : V} (hx : x ∈ S.members b) :
    ownerImage N hNZ f hf hv hFree hN x ∈ (rg).gluedSystem.members (actualTagImage N hNZ f hf hv hFree hN b) := by
  let i := keyOf S root hConn (.inr b)
  let y : points S root hConn i := ⟨x,block_members_in_packet S root hConn hFree i ⟨b,rfl⟩ hx⟩
  change ownerImage N hNZ f hf hv hFree hN x ∈
    ((rg).pointIn (addr' i)) '' (present H (addr' i)).S.members (mtag i ⟨b,rfl⟩)
  refine ⟨mpoint i y,?_ , point_for_local N hNZ f hf hv hFree hN i y⟩
  exact (actual_incidence_matches (rebased N hNZ f hf hv hFree hN i)
    (present H (addr' i)) ⟨b,rfl⟩ y).mpr hx

theorem mapped_piece_adj_iff (b : B) {x y : V} (hx : x ∈ S.members b) (hy : y ∈ S.members b) :
    ((rg).gluedSystem.piece (actualTagImage N hNZ f hf hv hFree hN b)).Adj
      (ownerImage N hNZ f hf hv hFree hN x) (ownerImage N hNZ f hf hv hFree hN y) ↔
      (S.piece b).Adj x y := by
  let i := keyOf S root hConn (.inr b)
  let x' : points S root hConn i := ⟨x,block_members_in_packet S root hConn hFree i ⟨b,rfl⟩ hx⟩
  let y' : points S root hConn i := ⟨y,block_members_in_packet S root hConn hFree i ⟨b,rfl⟩ hy⟩
  have he := ((rg).glued_local_edges_exact (addr' i) (mtag i ⟨b,rfl⟩) (mpoint i x') (mpoint i y')).trans
    (actual_adjacency_matches (rebased N hNZ f hf hv hFree hN i) (present H (addr' i)) ⟨b,rfl⟩ x' y')
  change ((rg).gluedSystem.piece (actualTagImage N hNZ f hf hv hFree hN b)).Adj
    ((rg).point (addr' i) (mpoint i x')) ((rg).point (addr' i) (mpoint i y')) ↔
      (S.piece b).Adj x y at he
  rw [point_for_local N hNZ f hf hv hFree hN i x',point_for_local N hNZ f hf hv hFree hN i y'] at he
  exact he

def glueMap : S.Map (rg).gluedSystem where
  point := ⟨ownerImage N hNZ f hf hv hFree hN,ownerImage_inj N hNZ f hf hv hFree hN⟩
  tag := ⟨actualTagImage N hNZ f hf hv hFree hN,actualTagImage_inj N hNZ f hf hv hFree hN⟩
  mapMem := mapped_member_iff N hNZ f hf hv hFree hN _
  mapEdge h := (mapped_piece_adj_iff N hNZ f hf hv hFree hN _
    (S.supported h).1 (S.supported h).2).mpr h
  reflectEdge hx hy := (mapped_piece_adj_iff N hNZ f hf hv hFree hN _ hx hy).mp

theorem glueMap_onto : CountablePackets.OntoMembers (glueMap N hNZ f hf hv hFree hN) := by
  intro b
  apply Set.Subset.antisymm
  · let i := keyOf S root hConn (.inr b)
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨y,rfl⟩ := (mpoint i).surjective w
    have hy := (actual_incidence_matches (rebased N hNZ f hf hv hFree hN i)
      (present H (addr' i)) ⟨b,rfl⟩ y).mp hw
    exact ⟨y.val,hy,(point_for_local N hNZ f hf hv hFree hN i y).symm⟩
  · rintro z ⟨x,hx,rfl⟩
    exact (glueMap N hNZ f hf hv hFree hN).mapMem hx

#print axioms glueMap
#print axioms glueMap_onto

#print axioms addr_inj
#print axioms addr_body
#print axioms ownerImage_inj
#print axioms matched_external_owner
#print axioms point_for_local

theorem receiver_nonseparable (H : SimpleGraph W) (r : W) :
    ∀ b, OrdinaryBlocks.Nonseparable ((receiverGraft H r).gluedSystem.piece b) := by
  rintro ⟨a,b⟩
  exact InternalSparse.SplitCompletion.nonseparable_map
    ((receiverGraft H r).pointIn a) ((present H a).nonsep b)

theorem receiver_countable_pieces (H : SimpleGraph W) (r : W) :
    ∀ b, Cardinal.mk ((receiverGraft H r).gluedSystem.members b) ≤ ℵ₀ := by
  apply (receiverGraft H r).glued_members_countable
  intro a b
  exact (Cardinal.mk_subtype_le _).trans (pt_countable (present H a))

theorem receiver_strict_cap {κ : Cardinal.{u}} (H : SimpleGraph W) (r : W) (hκ : ℵ₀ < κ)
    (h : ∀ w, valency H w < κ) :
    ∀ x, valency (receiverGraft H r).gluedSystem.graph x < κ := by
  classical
  intro x
  by_cases hx : IsExit H r x
  · exact (raw_exit_degree_le H r x hx).trans_lt (h _)
  · have hs := nonexit_star H r x hx
    have hLE : valency (receiverGraft H r).gluedSystem.graph x ≤ ℵ₀ := by
      let E := (receiverGraft H r).pointIn x.1
      have he : E x.2.val = x := (receiverGraft H r).point_owned x.2
      rw [← he]
      change Cardinal.mk ((receiverGraft H r).gluedSystem.graph.neighborSet (E x.2.val)) ≤ ℵ₀
      have hsurj : Function.Surjective (fun y : (present H x.1).S.graph.neighborSet x.2.val =>
          (⟨E y.val,by rw [← hs]; exact ⟨y.val,y.property,rfl⟩⟩ :
          (receiverGraft H r).gluedSystem.graph.neighborSet (E x.2.val))) := by
        intro y
        have hy : y.val ∈ E '' (present H x.1).S.graph.neighborSet x.2.val := by
          rw [show E '' (present H x.1).S.graph.neighborSet x.2.val = _ from hs]
          exact y.property
        obtain ⟨z,hz,he⟩ := hy
        exact ⟨⟨z,hz⟩,Subtype.ext he⟩
      exact (Cardinal.mk_le_of_surjective hsurj).trans
        ((Cardinal.mk_subtype_le _).trans (pt_countable (present H x.1)))
    exact hLE.trans_lt hκ

theorem image_isExit_iff (x : V) :
    IsExit H (targetStart N hNZ f) (ownerImage N hNZ f hf hv hFree hN x) ↔
      ℵ₀ < childWeight S root hConn x := by
  let i := keyOf S root hConn (.inl x)
  let p : points S root hConn i := ⟨x,Or.inl rfl⟩
  change (∃ n, (n,mpoint i p) ∈ (present H (addr' i)).exits) ↔ _
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨z,_,hz⟩ := (actual_exit_matches (rebased N hNZ f hf hv hFree hN i)
      (present H (addr' i)) n p).mp h
    change x = z.val at hz
    rw [hz]
    exact z.property.2
  · intro h
    let z : Exits i := ⟨x,rfl,h⟩
    refine ⟨exitNumber N i z,?_⟩
    exact (actual_exit_matches (rebased N hNZ f hf hv hFree hN i)
      (present H (addr' i)) _ p).mpr ⟨z,rfl,rfl⟩

theorem receiving_gate_exact (x : V) (hHigh : ℵ₀ < childWeight S root hConn x) :
    valency H (exitVertex H (targetStart N hNZ f) (ownerImage N hNZ f hf hv hFree hN x)
      ((image_isExit_iff N hNZ f hf hv hFree hN x).mpr hHigh)) = childWeight S root hConn x := by
  let i := keyOf S root hConn (.inl x)
  let p : points S root hConn i := ⟨x,Or.inl rfl⟩
  let e := gateFor N x hHigh
  let a := ownerImage N hNZ f hf hv hFree hN x
  have hE : IsExit H (targetStart N hNZ f) a := (image_isExit_iff N hNZ f hf hv hFree hN x).mpr hHigh
  have hM : (e.2.val,mpoint i p) ∈ (present H (addr' i)).exits :=
    (actual_exit_matches (rebased N hNZ f hf hv hFree hN i) (present H (addr' i)) _ p).mpr
      ⟨⟨x,rfl,hHigh⟩,rfl,rfl⟩
  have he0 := exitVertex_exact H (targetStart N hNZ f) a hE hM
  change (state H (addr' i)).accepted.raw.exits e.2.val = _ at he0
  rw [addr_read_exit N hNZ f hf hv hFree hN] at he0
  have he1 : exitAt (frame N hNZ) i e.2.val = some (.inl (gate (frame N hNZ) e)) :=
    (exitAt_some (frame N hNZ)).mpr ⟨e.2.property,rfl⟩
  rw [he1] at he0
  have hGate : f (.inl (gate (frame N hNZ) e)) = exitVertex H (targetStart N hNZ f) a hE :=
    Option.some.inj he0
  rw [← hGate,← hv (.inl (gate (frame N hNZ) e))]
  have hm := gate_degree (frame N hNZ) e
  change valency (CodeG N hNZ) (.inl (gate (frame N hNZ) e)) =
    childWeight S root hConn (actualExit N e) at hm
  rw [hm]
  rw [gate_actual]

theorem glueMap_whole_star_if_nonexit (x : V) (hx : ¬ ℵ₀ < childWeight S root hConn x) :
    FillsStar S.graph (rg).gluedSystem.graph (glueMap N hNZ f hf hv hFree hN).point x := by
  let a := ownerImage N hNZ f hf hv hFree hN x
  let i := keyOf S root hConn (.inl x)
  let p : points S root hConn i := ⟨x,Or.inl rfl⟩
  have hNo : ¬ IsExit H (targetStart N hNZ f) a :=
    fun z => hx ((image_isExit_iff N hNZ f hf hv hFree hN x).mp z)
  have hStar := nonexit_star H (targetStart N hNZ f) a hNo
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact (glueMap N hNZ f hf hv hFree hN).graphHom.map_adj hy
  · intro z hz
    change z ∈ (rg).gluedSystem.graph.neighborSet a at hz
    have he : (rg).pointIn a.1 a.2.val = a := (rg).point_owned a.2
    rw [← he,← hStar] at hz
    obtain ⟨y,hy,hey⟩ := hz
    change (present H (addr' i)).S.graph.Adj (mpoint i p) y at hy
    obtain ⟨q,rfl⟩ := (mpoint i).surjective y
    obtain ⟨b,hb⟩ := iSup_adj.mp hy
    obtain ⟨c,rfl⟩ := (mtag i).surjective b
    have hs : (S.piece c.val).Adj x q.val :=
      (actual_adjacency_matches (rebased N hNZ f hf hv hFree hN i)
        (present H (addr' i)) c p q).mp hb
    refine ⟨q.val,S.piece_le c.val hs,?_⟩
    change ownerImage N hNZ f hf hv hFree hN q.val = _
    exact (point_for_local N hNZ f hf hv hFree hN i q).symm.trans hey

theorem glueMap_valency (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀) :
    PreservesValency S.graph (rg).gluedSystem.graph (glueMap N hNZ f hf hv hFree hN).point := by
  let e := glueMap N hNZ f hf hv hFree hN
  intro x
  by_cases hHigh : ℵ₀ < childWeight S root hConn x
  · let a := ownerImage N hNZ f hf hv hFree hN x
    have hE : IsExit H (targetStart N hNZ f) a := (image_isExit_iff N hNZ f hf hv hFree hN x).mpr hHigh
    have hUp := (raw_exit_degree_le H (targetStart N hNZ f) a hE).trans_eq
      (receiving_gate_exact N hNZ f hf hv hFree hN x hHigh)
    apply le_antisymm ?_ (hUp.trans_eq (source_exact_high hFree hCnt hHigh).symm)
    let m (y : S.graph.neighborSet x) : (rg).gluedSystem.graph.neighborSet (e.point x) :=
      ⟨e.point y.val,e.graphHom.map_adj y.property⟩
    exact Cardinal.mk_le_of_injective (f := m) (fun _ _ h =>
      Subtype.ext (e.point.injective (congrArg Subtype.val h)))
  · exact valency_of_fillsStar e (glueMap_whole_star_if_nonexit N hNZ f hf hv hFree hN x hHigh)

include hf hv hFree hN in
theorem connected_packet_embedding (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀)
    (hG : S.graph.Preconnected) :
    let T := (rg).gluedSystem
    ∃ e : S.Map T, CountablePackets.OntoMembers e ∧
      PreservesEDist S.graph T.graph e.point ∧
      PreservesValency S.graph T.graph e.point ∧
      (∀ x, valency S.graph x ≤ ℵ₀ → FillsStar S.graph T.graph e.point x) := by
  let e := glueMap N hNZ f hf hv hFree hN
  have hO := glueMap_onto N hNZ f hf hv hFree hN
  refine ⟨e,hO,preservesEDist_of_onto e hO hG (receiver_acyclic H _),
    glueMap_valency N hNZ f hf hv hFree hN hCnt,?_⟩
  intro x hx
  have hChild : childWeight S root hConn x ≤ valency S.graph x :=
    child_weight_below_degree S root hConn (fun {_ _ _ _} h k => InternalSparse.tag_unique S hFree h.ne
      (S.supported h).1 (S.supported h).2 (S.supported k).1 (S.supported k).2) x
  exact glueMap_whole_star_if_nonexit N hNZ f hf hv hFree hN x (not_lt.mpr (hChild.trans hx))

#print axioms receiver_strict_cap
#print axioms receiving_gate_exact
#print axioms glueMap_whole_star_if_nonexit
#print axioms connected_packet_embedding

end
end IU.Root.BlockIncidence.PacketJoin
