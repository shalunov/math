module
public import CanonicalPacketCutExact
public import CodedPacketForestExact
public import SingularSparseConnector

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.PacketSource
open PacketCut

noncomputable section
variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)

abbrev cut := packetOrientation S root hConn
abbrev full := FullOrientation S root hConn

abbrev Key := {r : V ⊕ B // first (cut S root hConn) r = r}

theorem first_of_first (x : V ⊕ B) :
    first (cut S root hConn) (first (cut S root hConn) x) = first (cut S root hConn) x := by
  classical
  conv_lhs => rw [first]
  rw [dite_eq_right (first_no_parent (cut S root hConn) x)]

def keyOf (x : V ⊕ B) : Key S root hConn :=
  ⟨first (cut S root hConn) x,first_of_first S root hConn x⟩

abbrev Owned (i : Key S root hConn) := {x : V // (keyOf S root hConn (.inl x)).val = i.val}
abbrev Tags (i : Key S root hConn) := {b : B // (keyOf S root hConn (.inr b)).val = i.val}

def External (i : Key S root hConn) (x : V) : Prop :=
  (full S root hConn).R (.inl x) i.val

def points (i : Key S root hConn) : Set V :=
  {x | (keyOf S root hConn (.inl x)).val = i.val ∨ External S root hConn i x}

theorem external_unique (i : Key S root hConn) {x y : V}
    (hx : External S root hConn i x) (hy : External S root hConn i y) : x = y :=
  Sum.inl.inj ((full S root hConn).unique hx hy)

theorem external_is_high (i : Key S root hConn) {x : V} (h : External S root hConn i x) :
    ℵ₀ < childWeight S root hConn x := by
  apply lt_of_not_ge
  intro hn
  have hNo := first_no_parent (cut S root hConn) i.val
  rw [i.property] at hNo
  exact hNo ⟨.inl x,hn,h.2⟩

theorem first_rank_le (x : V ⊕ B) :
    (cut S root hConn).rank (keyOf S root hConn x).val ≤ (cut S root hConn).rank x := by
  have h := first_to_self (cut S root hConn) x
  have aux {a b} (h : Relation.ReflTransGen (cut S root hConn).R a b) :
      (cut S root hConn).rank a ≤ (cut S root hConn).rank b := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (le_of_lt ((cut S root hConn).raises h))
  exact aux h

theorem external_earlier (i : Key S root hConn) {x : V} (h : External S root hConn i x) :
    (cut S root hConn).rank (keyOf S root hConn (.inl x)).val < (cut S root hConn).rank i.val :=
  (first_rank_le S root hConn (.inl x)).trans_lt ((full S root hConn).raises h)

theorem block_members_in_packet (hFree : CycleFree S.incidence) (i : Key S root hConn)
    (b : Tags S root hConn i) {x : V} (hx : x ∈ S.members b.val) : x ∈ points S root hConn i := by
  have h := full_root_edge_direction S.incidence (.inl root) hConn hFree (S.pointPiece hx)
  rcases h with (ha|ha)
  · by_cases hLow : childWeight S root hConn x ≤ ℵ₀
    · exact Or.inl ((cut_keeps_low_point_to_child S root hConn b.val x hLow ha).symm.trans b.property)
    · exact Or.inr (show (full S root hConn).R (.inl x) i.val from by
        have he : Sum.inr b.val = i.val := 
          (cut_high_child_first S root hConn b.val x (lt_of_not_ge hLow) ha).symm.trans b.property
        rwa [← he])
  · exact Or.inl ((cut_keeps_block_to_child S root hConn b.val x ha).trans b.property)

def localSystem (i : Key S root hConn) :
    System (points S root hConn i) (Tags S root hConn i) where
  members b := {x | x.val ∈ S.members b.val}
  piece b := (S.piece b.val).induce _
  supported := fun h => S.supported h

def includeInc (i : Key S root hConn) :
    (localSystem S root hConn i).incidence ↪g S.incidence where
  toFun v := Sum.map Subtype.val Subtype.val v
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  map_rel_iff' := by rintro (x|x) (y|y) <;> rfl

theorem local_acyclic (hFree : CycleFree S.incidence) (i : Key S root hConn) :
    CycleFree (localSystem S root hConn i).incidence :=
  fun _ w hw => hFree (w.map (includeInc S root hConn i).toHom)
    (hw.map (includeInc S root hConn i).injective)

theorem local_nonseparable (hFree : CycleFree S.incidence)
    (hN : ∀ b, OrdinaryBlocks.Nonseparable (S.piece b))
    (i : Key S root hConn) (b : Tags S root hConn i) :
    OrdinaryBlocks.Nonseparable ((localSystem S root hConn i).piece b) :=
  InternalSparse.SparseConnector.nonseparable_induce_of_support_subset
    (fun x hx => block_members_in_packet S root hConn hFree i b
      (by obtain ⟨y,hy⟩ := hx; exact (S.supported hy).1))
    (hN b.val)

theorem localPoint_countable (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀)
    (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y)
    (i : Key S root hConn) : Cardinal.mk (points S root hConn i) ≤ ℵ₀ := by
  apply Cardinal.mk_le_aleph0_iff.mpr
  have hc : {p | first (packetOrientation S root hConn) p = i.val}.Countable :=
    packet_members_countable S root hConn hCnt hNZ i.val
  have hOwned : {x : V | (keyOf S root hConn (.inl x)).val = i.val}.Countable := by
    exact hc.preimage Sum.inl_injective
  have hExt : {x | External S root hConn i x}.Countable :=
    Set.Subsingleton.countable (fun _ hx _ hy => external_unique S root hConn i hx hy)
  exact hOwned.union hExt

theorem localTag_countable (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀)
    (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y)
    (i : Key S root hConn) : Cardinal.mk (Tags S root hConn i) ≤ ℵ₀ := by
  apply Cardinal.mk_le_aleph0_iff.mpr
  have hc : {p | first (packetOrientation S root hConn) p = i.val}.Countable :=
    packet_members_countable S root hConn hCnt hNZ i.val
  exact hc.preimage Sum.inr_injective

def liftInside (i : Key S root hConn) (v : V ⊕ B)
    (h : (keyOf S root hConn v).val = i.val) :
    points S root hConn i ⊕ Tags S root hConn i :=
  match v with
  | .inl x => .inl ⟨x,Or.inl h⟩
  | .inr b => .inr ⟨b,h⟩

theorem liftInside_inc (i : Key S root hConn) (v w : V ⊕ B)
    (h : (keyOf S root hConn v).val = i.val) (h' : (keyOf S root hConn w).val = i.val)
    (ha : S.incidence.Adj v w) :
    (localSystem S root hConn i).incidence.Adj (liftInside S root hConn i v h)
      (liftInside S root hConn i w h') := by
  cases v <;> cases w <;> exact ha

theorem local_reaches_inside (i : Key S root hConn)
    {v w : V ⊕ B} (h : (keyOf S root hConn v).val = i.val)
    (hPath : Relation.ReflTransGen (cut S root hConn).R v w) :
    ∃ h' : (keyOf S root hConn w).val = i.val,
      (localSystem S root hConn i).incidence.Reachable (liftInside S root hConn i v h)
        (liftInside S root hConn i w h') := by
  induction hPath with
  | refl => exact ⟨h,Reachable.refl _⟩
  | @tail y z _ hEdge ih =>
    obtain ⟨hy,hR⟩ := ih
    have hz : (keyOf S root hConn z).val = i.val := (first_of_edge _ hEdge).trans hy
    have hf := liftInside_inc S root hConn i y z hy hz (actual_wrapper_adj _ _ _ hEdge)
    exact ⟨hz,hR.trans hf.reachable⟩

theorem localInc_preconnected (i : Key S root hConn) :
    (localSystem S root hConn i).incidence.Preconnected := by
  let a := liftInside S root hConn i i.val i.property
  have reaches (z : points S root hConn i ⊕ Tags S root hConn i) :
      (localSystem S root hConn i).incidence.Reachable a z := by
    rcases z with (⟨x,hx⟩|⟨b,hb⟩)
    · rcases hx with hIn|hExt
      · have hr := first_to_self (cut S root hConn) (.inl x)
        change first (cut S root hConn) (.inl x) = i.val at hIn
        have hR : Relation.ReflTransGen (cut S root hConn).R i.val (.inl x) := hIn ▸ hr
        exact (local_reaches_inside S root hConn i i.property hR).choose_spec
      · have hAdj := actual_wrapper_adj _ _ _ hExt
        have hi : ∃ b : B, i.val = .inr b := by
          cases hh : i.val with
          | inl y => rw [hh] at hAdj; exact hAdj.elim
          | inr y => exact ⟨y,rfl⟩
        obtain ⟨b,he⟩ := hi
        have hb : S.incidence.Adj (.inl x) (.inr b) := he ▸ hAdj
        have hB : (keyOf S root hConn (.inr b)).val = i.val := he ▸ i.property
        have ha : a = .inr ⟨b,hB⟩ := by
          unfold a
          rcases i with ⟨v,hv⟩
          change v = .inr b at he
          subst v
          rfl
        rw [ha]
        exact (show (localSystem S root hConn i).incidence.Adj (.inl ⟨x,Or.inr hExt⟩)
          (.inr ⟨b,hB⟩) from hb).symm.reachable
    · have hr := first_to_self (cut S root hConn) (.inr b)
      change first (cut S root hConn) (.inr b) = i.val at hb
      have hR : Relation.ReflTransGen (cut S root hConn).R i.val (.inr b) := hb ▸ hr
      exact (local_reaches_inside S root hConn i i.property hR).choose_spec
  exact fun x y => (reaches x).symm.trans (reaches y)

#print axioms block_members_in_packet
#print axioms local_acyclic
#print axioms local_nonseparable
#print axioms localPoint_countable
#print axioms localTag_countable
#print axioms localInc_preconnected

namespace FrameSource
open PacketDictionary PacketEncode PacketDecode PacketRay

variable {V B : Type u} {S : System V B} {root : V} {hConn : S.incidence.Preconnected}

structure Numbering (S : System V B) (root : V) (hConn : S.incidence.Preconnected) where
  pt : ∀ i : Key S root hConn, points S root hConn i ↪ ℕ
  tg : ∀ i : Key S root hConn, Tags S root hConn i ↪ ℕ

def numbering (hCnt : ∀ b, Cardinal.mk (S.members b) ≤ ℵ₀)
    (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y) :
    Numbering S root hConn where
  pt i := (number_countable_packet
    (localPoint_countable S root hConn hCnt hNZ i) (localTag_countable S root hConn hCnt hNZ i)).1.some
  tg i := (number_countable_packet
    (localPoint_countable S root hConn hCnt hNZ i) (localTag_countable S root hConn hCnt hNZ i)).2.some

variable (N : Numbering S root hConn)

abbrev Exits (i : Key S root hConn) :=
  {x : V // (keyOf S root hConn (.inl x)).val = i.val ∧ ℵ₀ < childWeight S root hConn x}

def exitNumber (i : Key S root hConn) : Exits i ↪ ℕ :=
  ⟨fun x => N.pt i ⟨x.val,Or.inl x.property.1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun p : points S root hConn i => p.val) ((N.pt i).injective h))⟩

def exitIndex (i : Key S root hConn) : Set ℕ := Set.range (exitNumber N i)
abbrev ExitGate := Σ i : Key S root hConn, exitIndex N i

def actualExitEquiv (i : Key S root hConn) : Exits i ≃ exitIndex N i :=
  Equiv.ofInjective (exitNumber N i) (exitNumber N i).injective

def actualExit (e : ExitGate N) : V := ((actualExitEquiv N e.1).symm e.2).val

def gateFor (x : V) (hx : ℵ₀ < childWeight S root hConn x) : ExitGate N :=
  let i := keyOf S root hConn (.inl x)
  ⟨i,actualExitEquiv N i ⟨x,rfl,hx⟩⟩

theorem gate_actual (x : V) (hx : ℵ₀ < childWeight S root hConn x) :
    actualExit N (gateFor N x hx) = x := by
  unfold actualExit gateFor
  rw [Equiv.symm_apply_apply]

def port (i : Key S root hConn) : Option (points S root hConn i) := by
  classical
  exact if h : ∃ x, External S root hConn i x then
    some ⟨h.choose,Or.inr h.choose_spec⟩ else none

def up (i : Key S root hConn) : Option (ExitGate N) := by
  classical
  exact if h : ∃ x, External S root hConn i x then
    some (gateFor N h.choose (external_is_high S root hConn i h.choose_spec)) else none

theorem up_eq {i : Key S root hConn} {e : ExitGate N} (he : up N i = some e) :
    External S root hConn i (actualExit N e) ∧ (keyOf S root hConn (.inl (actualExit N e))) = e.1 := by
  classical
  unfold up at he
  split at he
  · rename_i h
    have he' := (Option.some.inj he).symm
    subst e
    rw [gate_actual]
    exact ⟨h.choose_spec,rfl⟩
  · cases he

theorem up_for_external {i : Key S root hConn} {x : V} (h : External S root hConn i x) :
    up N i = some (gateFor N x (external_is_high S root hConn i h)) := by
  classical
  have he : ∃ y, External S root hConn i y := ⟨x,h⟩
  unfold up
  rw [dite_eq_left he]
  have hh : he.choose = x := external_unique S root hConn i he.choose_spec h
  subst x
  rfl

theorem port_eq_iff {i : Key S root hConn} {x : points S root hConn i} :
    port i = some x ↔ External S root hConn i x.val := by
  classical
  unfold port
  constructor
  · intro h
    split at h
    · rename_i h'
      exact (congrArg Subtype.val (Option.some.inj h)) ▸ h'.choose_spec
    · cases h
  · intro h
    have hh : ∃ y, External S root hConn i y := ⟨x.val,h⟩
    rw [dite_eq_left hh]
    exact congrArg some (Subtype.ext (external_unique S root hConn i hh.choose_spec h))

def stageRank (i : Key S root hConn) : ℕ := (cut S root hConn).rank i.val

theorem up_earlier {i : Key S root hConn} {e : ExitGate N} (he : up N i = some e) :
    stageRank e.1 < stageRank i := by
  obtain ⟨h,hi⟩ := up_eq N he
  rw [← hi]
  exact external_earlier S root hConn i h

def depth (i : Key S root hConn) : ℕ := by
  exact match he : up N i with
  | none => 0
  | some e => depth e.1 + e.2.val + 2
termination_by stageRank i
decreasing_by exact up_earlier N he

theorem depth_at_up {i : Key S root hConn} {e : ExitGate N} (he : up N i = some e) :
    depth N i = depth N e.1 + e.2.val + 2 := by
  rw [depth,he]

def weight (e : ExitGate N) : Cardinal.{u} := childWeight S root hConn (actualExit N e)

theorem weight_high (e : ExitGate N) : ℵ₀ < weight N e :=
  ((actualExitEquiv N e.1).symm e.2).property.2

theorem enough_starts
    (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y) (e : ExitGate N) :
    Cardinal.mk {i // up N i = some e} ≤ weight N e := by
  classical
  have hExt (i : {i // up N i = some e}) :
      ∃ b, i.val.val = .inr b ∧ (full S root hConn).R (.inl (actualExit N e)) (.inr b) := by
    have h := (up_eq N i.property).1
    cases hi : i.val.val with
    | inl x =>
      have hp := actual_wrapper_adj _ _ _ h
      rw [hi] at hp
      exact hp.elim
    | inr b =>
      exact ⟨b,rfl,by rw [← hi]; exact h⟩
  let f (i : {i // up N i = some e}) : ChildTag S root hConn (actualExit N e) :=
    ⟨(hExt i).choose,(hExt i).choose_spec.2⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    exact (hExt i).choose_spec.1.trans
      ((congrArg (fun b : ChildTag S root hConn (actualExit N e) => Sum.inr b.val) h).trans
        (hExt j).choose_spec.1.symm)
  exact (Cardinal.mk_le_of_injective hf).trans (child_tag_le_actual_weight S root hConn hNZ _)

def namedExit (i : Key S root hConn) : Set (ℕ × points S root hConn i) :=
  {p | ∃ x : Exits i, p.1 = exitNumber N i x ∧ p.2.val = x.val}

def packet (i : Key S root hConn) : Packet :=
  namePacket (localSystem S root hConn i) (N.pt i) (N.tg i) (port i) (namedExit N i)

theorem packet_exit_flag (i : Key S root hConn) (n : ℕ) :
    (∃ j, (n,j) ∈ (packet N i).numberedExit) ↔ n ∈ exitIndex N i := by
  constructor
  · rintro ⟨j,x,_,y,hn,_⟩
    exact ⟨y,hn.symm⟩
  · rintro ⟨y,rfl⟩
    let p : points S root hConn i := ⟨y.val,Or.inl y.property.1⟩
    exact ⟨N.pt i p,p,rfl,⟨y,rfl,rfl⟩⟩

def frame (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y) :
    Frame (Key S root hConn) where
  bits i := packetReal (packet N i)
  exits := exitIndex N
  up := up N
  depth := depth N
  depth_ok := fun he => depth_at_up N he
  weight := weight N
  weight_high := weight_high N
  enough := enough_starts N hNZ

def frame_accepted_start
    (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y)
    (admissible : Packet → Prop) (hA : ∀ i, admissible (packet N i))
    (i : Key S root hConn) :
    Accepted admissible (PacketEncode.graph (frame N hNZ)) (.inl (stem (frame N hNZ) i 0))
      ((parent (frame N hNZ) (stem (frame N hNZ) i 0)).map Sum.inl) where
  raw := ray (frame N hNZ) i
  body := packet N i
  admissible_body := hA i
  real_eq := funext fun n => (ray_bits (frame N hNZ) i n).symm
  incoming_eq := by
    change ((port i).map (N.pt i)).isSome = (((up N i).map _).map Sum.inl).isSome
    classical
    unfold port up
    split <;> rfl
  exits_eq := fun n => by
    rw [ray_exits]
    unfold exitAt
    classical
    split
    · rename_i hx
      exact ⟨fun _ => (packet_exit_flag N i n).mpr hx, fun _ => rfl⟩
    · rename_i hx
      constructor
      · intro h
        cases h
      · intro h
        exact (hx ((packet_exit_flag N i n).mp h)).elim

theorem frame_exists_genuine {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hV : Cardinal.mk V ≤ κ) (hB : Cardinal.mk B ≤ κ)
    (hz : ∀ x, valency S.graph x < κ)
    (hTag : ∀ ⦃b c : B⦄ ⦃x y : V⦄, (S.piece b).Adj x y → (S.piece c).Adj x y → b = c)
    (hNZ : ∀ b x, x ∈ S.members b → ∃ y, (S.piece b).Adj x y) :
    let F := frame N hNZ
    Cardinal.mk (PacketExit.Padded (fillers F)) ≤ κ ∧ CycleFree (PacketEncode.graph F) ∧
      ∀ x, valency (PacketEncode.graph F) x < κ := by
  have hKey : Cardinal.mk (Key S root hConn) ≤ κ := by
    refine (Cardinal.mk_subtype_le _).trans ?_
    rw [Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact (add_le_add hV hB).trans_eq (Cardinal.add_eq_self hκ.le)
  exact coded_forest_exists (frame N hNZ) hκ hKey
    (fun e => (child_weight_below_degree S root hConn hTag (actualExit N e)).trans_lt (hz _))

#print axioms numbering
#print axioms up_earlier
#print axioms enough_starts
#print axioms frame_accepted_start
#print axioms frame_exists_genuine
end FrameSource

end
end IU.Root.BlockIncidence.PacketSource
