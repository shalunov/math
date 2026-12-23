module
public import SemanticPacketsExact
public import PacketGraftExact

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.PacketReceiver
open PacketSemantic PacketDecode PacketRay PacketGraft
noncomputable section

variable {W : Type u} (H : SimpleGraph W)

structure State (H : SimpleGraph W) where
  root : W
  parent : Option W
  accepted : Accepted (admissible.{u}) H root parent

def atStart (x : W) (p : Option W) : Option (State H) :=
  (run admissible H x p).map (State.mk x p)

def next (s : State H) (k : ℕ × W) : Option (State H) := by
  classical
  exact match s.accepted.raw.exits k.1 with
    | none => none
    | some a => if H.Adj a k.2 ∧ k.2 ≠ s.accepted.raw.point k.1 then
          atStart H k.2 (some a)
        else none

/-- One valid step goes through an actual high exit and outwards along
a new forest edge. Histories grow by cons, so their parent is the tail. -/
def follow (r : W) : List (ℕ × W) → Option (State H)
  | [] => atStart H r none
  | k :: xs => (follow r xs).bind (fun s => next H s k)

abbrev Address (r : W) := {a : List (ℕ × W) // follow H r a ≠ none}

def state {r : W} (a : Address H r) : State H :=
  (follow H r a.val).get (Option.isSome_iff_ne_none.mpr a.property)

theorem follow_state {r : W} (a : Address H r) : follow H r a.val = some (state H a) := by
  exact (Option.some_get _).symm

theorem follow_step {r : W} (a : Address H r) (k : ℕ × W) :
    follow H r (k :: a.val) = next H (state H a) k := by
  rw [follow,follow_state H a]
  rfl

theorem next_exact {s t : State H} {k : ℕ × W} (h : next H s k = some t) :
    ∃ x, s.accepted.raw.exits k.1 = some x ∧ H.Adj x k.2 ∧
      k.2 ≠ s.accepted.raw.point k.1 ∧ t.root = k.2 ∧ t.parent = some x := by
  classical
  unfold next at h
  split at h
  · cases h
  · rename_i x hx
    split at h
    · rename_i ha
      obtain ⟨a,_,he⟩ := Option.map_eq_some_iff.mp h
      subst t
      exact ⟨x,hx,ha.1,ha.2,rfl,rfl⟩
    · cases h

theorem next_accepts {s : State H} {k : ℕ × W} {x : W}
    (he : s.accepted.raw.exits k.1 = some x) (ha : H.Adj x k.2)
    (hn : k.2 ≠ s.accepted.raw.point k.1) {b : Accepted admissible H k.2 (some x)}
    (hr : run admissible H k.2 (some x) = some b) :
    next H s k = some (State.mk k.2 (some x) b) := by
  classical
  unfold next
  rw [he]
  change (if H.Adj x k.2 ∧ k.2 ≠ s.accepted.raw.point k.1 then atStart H k.2 (some x) else none) = _
  rw [ite_eq_left ⟨ha,hn⟩]
  unfold atStart
  rw [hr]
  rfl

def present {r : W} (a : Address H r) : Presentation.{u} (state H a).accepted.body :=
  (state H a).accepted.admissible_body.some

theorem child_parent_exists {r : W} {k : ℕ × W} {l : List (ℕ × W)}
    (h : follow H r (k :: l) ≠ none) : follow H r l ≠ none := by
  intro he
  apply h
  rw [follow,he]
  rfl

theorem exit_of_child {r : W} {k : ℕ × W} {l : List (ℕ × W)}
    (h : follow H r (k :: l) ≠ none) :
    ∃ x, (state H (⟨l,child_parent_exists H h⟩ : Address H r)).accepted.raw.exits k.1 =
      some x ∧ H.Adj x k.2 ∧
      k.2 ≠ (state H (⟨l,child_parent_exists H h⟩ : Address H r)).accepted.raw.point k.1 ∧
      (state H (⟨k::l,h⟩ : Address H r)).root = k.2 ∧
      (state H (⟨k::l,h⟩ : Address H r)).parent = some x := by
  let a : Address H r := ⟨l,child_parent_exists H h⟩
  let b : Address H r := ⟨k::l,h⟩
  have hb : next H (state H a) k = some (state H b) :=
    (follow_step H a k).symm.trans (follow_state H b)
  exact next_exact H hb

def namedOwner {r : W} (a : Address H r) (n : ℕ)
    (h : ∃ j, (n,j) ∈ (state H a).accepted.body.numberedExit) :
    {x : (present H a).X // some x ≠ (present H a).port} :=
  let he := actual_exit_available (present H a) _ h
  ⟨he.choose,(present H a).exits_owned _ _ he.choose_spec⟩

theorem namedOwner_exit {r : W} (a : Address H r) (n : ℕ) (h) :
    (n,(namedOwner H a n h).val) ∈ (present H a).exits :=
  (actual_exit_available (present H a) _ h).choose_spec

def parentOwner (r : W) (a : Address H r) :
    Option (Σ b : Address H r, {x : (present H b).X // some x ≠ (present H b).port}) := by
  classical
  rcases a with ⟨l,hl⟩
  cases l with
  | nil => exact none
  | cons k l =>
    let b : Address H r := ⟨l, child_parent_exists H hl⟩
    have hy := exit_of_child H hl
    have hBit : ((state H b).accepted.raw.exits k.1).isSome = true := by
      rw [hy.choose_spec.1]
      rfl
    have he := ((state H b).accepted.exits_eq k.1).mp hBit
    exact some ⟨b,namedOwner H b k.1 he⟩

theorem parentOwner_shape {r : W} {k : ℕ × W} {l : List (ℕ × W)}
    (h : follow H r (k :: l) ≠ none) :
    ∃ x : (present H (⟨l,child_parent_exists H h⟩ : Address H r)).X,
      ∃ hx : some x ≠ (present H (⟨l,child_parent_exists H h⟩ : Address H r)).port,
      parentOwner H r ⟨k::l,h⟩ = some ⟨⟨l,child_parent_exists H h⟩,⟨x,hx⟩⟩ ∧
      (k.1,x) ∈ (present H (⟨l,child_parent_exists H h⟩ : Address H r)).exits := by
  classical
  let a : Address H r := ⟨l,child_parent_exists H h⟩
  have hy := exit_of_child H h
  have hBit : ((state H a).accepted.raw.exits k.1).isSome = true := by
    rw [hy.choose_spec.1]
    rfl
  let he := ((state H a).accepted.exits_eq k.1).mp hBit
  exact ⟨(namedOwner H a k.1 he).val,(namedOwner H a k.1 he).property,rfl,namedOwner_exit H a k.1 he⟩

theorem root_no_parent {r : W} (h : follow H r [] ≠ none) :
    (state H (⟨[],h⟩ : Address H r)).parent = none := by
  have he := follow_state H (⟨[],h⟩ : Address H r)
  change atStart H r none = some (state H ⟨[],h⟩) at he
  obtain ⟨a,_,he⟩ := Option.map_eq_some_iff.mp he
  exact (congrArg State.parent he).symm

theorem actual_port_flag {r : W} (a : Address H r) :
    (present H a).port.isSome = (parentOwner H r a).isSome := by
  rw [actual_incoming_flag,(state H a).accepted.incoming_eq]
  rcases a with ⟨l,h⟩
  cases l with
  | nil =>
    rw [root_no_parent H h]
    rfl
  | cons k l =>
    obtain ⟨x,_,_,_,he⟩ := exit_of_child H h
    rw [he.2]
    rfl

def receiverGraft (r : W) :
    Graft (Address H r) (fun a => (present H a).X) (fun a => (present H a).B) where
  localSys a := (present H a).S
  port a := (present H a).port
  index a := a.val.length
  up := parentOwner H r
  proper := by
    intro a b x h
    rcases a with ⟨l,ha⟩
    cases l with
    | nil => cases h
    | cons k l =>
      obtain ⟨z,hz,he,_⟩ := parentOwner_shape H ha
      have hb : l = b.val := congrArg (fun p => p.1.val) (Option.some.inj (he.symm.trans h))
      change b.val.length < l.length+1
      rw [← hb]
      exact Nat.lt_succ_self _
  port_iff := actual_port_flag H

theorem receiver_acyclic (r : W) : CycleFree (receiverGraft H r).gluedSystem.incidence :=
  Graft.glued_incidence_cycleFree _ (fun a => (present H a).root) (fun a => (present H a).conn)
    (fun a => (present H a).free) (fun a => (present H a).root_port)

theorem address_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ) (r : W) :
    Cardinal.mk (Address H r) ≤ κ := by
  refine (Cardinal.mk_subtype_le _).trans ?_
  let _ : Nonempty (ℕ × W) := ⟨(0,r)⟩
  rw [Cardinal.mk_list_eq_max]
  apply max_le hκ ?_
  rw [Cardinal.mk_prod]
  simp only [Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero]
  exact (mul_le_mul' hκ hW).trans_eq (Cardinal.mul_eq_self hκ)

theorem receiver_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ) (r : W) :
    Cardinal.mk (receiverGraft H r).Points ≤ κ :=
  Graft.glued_card_le _ hκ (address_card H hκ hW r) (fun a => pt_countable (present H a))

#print axioms next_exact
#print axioms exit_of_child
#print axioms parentOwner_shape
#print axioms actual_port_flag
#print axioms receiver_acyclic
#print axioms receiver_size

end
end IU.Root.BlockIncidence.PacketReceiver
