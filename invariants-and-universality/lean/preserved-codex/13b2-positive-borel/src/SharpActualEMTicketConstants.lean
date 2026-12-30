import SharpActualEMTicketR3Prelude
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

theorem sharp_em_ticket_zero_def (V : ZFCModel.{0}) (z : Nat) :
    V.D (fun s => s z = V.empty) := by
  have h : V.D (fun s => ∀ x, ¬ V.mem x (s z)) := by int16410
  exact h.congr fun s => ⟨fun e => V.laws.ext _ _ fun x =>
    iff_of_false (e x) (V.laws.empty_spec x),fun e => by rw [e]; exact V.laws.empty_spec⟩

theorem sharp_em_ticket_inductive_def (V : ZFCModel.{0}) (i : Nat) :
    V.D (fun s => V.inductiveSet (s i)) := by
  have d : V.D (fun s => (∃ z, z = V.empty ∧ V.mem z (s i)) ∧
      ∀ x y, V.mem x (s i) → y = V.succ x → V.mem y (s i)) := by
    apply D.both
    · apply D.some
      exact (sharp_em_ticket_zero_def V 0).both (D.atom V 0 (i+1))
    · sets16410
  apply d.congr
  intro s
  constructor
  · rintro ⟨⟨_,rfl,z⟩,next⟩
    exact ⟨z,fun x h => next x _ h rfl⟩
  · rintro ⟨z,next⟩
    exact ⟨⟨_,rfl,z⟩,fun x y h e => e.symm ▸ next x h⟩

theorem sharp_em_ticket_omega_def (V : ZFCModel.{0}) (i : Nat) :
    V.D (fun s => s i = V.omega) := by
  have h : V.D (fun s => V.inductiveSet (s i) ∧ ∀ x, V.inductiveSet x → V.sub (s i) x) := by
    apply D.both (sharp_em_ticket_inductive_def V i)
    apply D.every
    exact (sharp_em_ticket_inductive_def V 0).imp (D.sub V (i+1) 0)
  apply h.congr
  intro s
  exact ⟨fun e => V.laws.ext _ _ fun x =>
    ⟨e.2 _ V.laws.infinity.1 x,V.laws.infinity.2 _ e.1 x⟩,fun e => by rw [e]; exact V.laws.infinity⟩

theorem sharp_em_ticket_tag_def (V : ZFCModel.{0}) (n i : Nat) :
    V.D (fun s => s i = sharpTag V n) := by
  induction n generalizing i with
  | zero => exact sharp_em_ticket_zero_def V i
  | succ n ih =>
    have h : V.D (fun s => ∃ y, y = sharpTag V n ∧ s i = V.succ y) := by
      apply D.some
      exact (ih 0).both (D.succEq V (i+1) 0)
    exact h.congr fun s => ⟨fun ⟨_,e,f⟩ => by rw [e] at f; exact f,fun e => ⟨_,rfl,e⟩⟩

theorem sharp_em_ticket_children_def (V : ZFCModel.{0}) (i : Nat) :
    V.D (fun s => s i = sharpChildrenTags V) := by
  have d : V.D (fun s => ∀ x, V.mem x (s i) ↔ x = sharpTag V 5 ∨
      x = sharpTag V 6 ∨ x = sharpTag V 7) := by
    apply D.every
    exact (D.atom V 0 (i+1)).iff ((sharp_em_ticket_tag_def V 5 0).either
      ((sharp_em_ticket_tag_def V 6 0).either (sharp_em_ticket_tag_def V 7 0)))
  have spec (x : V.obj) : V.mem x (sharpChildrenTags V) ↔
      x = sharpTag V 5 ∨ x = sharpTag V 6 ∨ x = sharpTag V 7 := by
    constructor
    · intro h
      obtain ⟨p,pp,xp⟩ := (V.laws.union_spec _ _).mp h
      rcases (V.laws.pair_spec _ _ _).mp pp with rfl|rfl
      · exact ((V.laws.pair_spec _ _ _).mp xp).elim Or.inl (fun e => .inr (.inl e))
      · exact .inr (.inr (((V.laws.pair_spec _ _ _).mp xp).elim id id))
    · rintro (rfl|rfl|rfl)
      · exact (sharp_child_tags V).1
      · exact (sharp_child_tags V).2.1
      · exact (sharp_child_tags V).2.2
  exact d.congr fun s => ⟨fun e => V.laws.ext _ _ fun x => (e x).trans (spec x).symm,
    fun e => by rw [e]; exact spec⟩

def sharpEMTicketConstants (V : ZFCModel.{0}) (w z one two eight children : V.obj) : Prop :=
  w = V.omega ∧ z = V.empty ∧ one = V.succ V.empty ∧ two = sharpActualBit V ∧
    eight = sharpTag V 8 ∧ children = sharpChildrenTags V

theorem sharp_em_ticket_constants_exact (V : ZFCModel.{0}) (w z one two eight children : V.obj) :
    sharpEMTicketConstants V w z one two eight children ↔
      w = V.omega ∧ z = V.empty ∧ one = V.succ V.empty ∧ two = sharpActualBit V ∧
      eight = sharpTag V 8 ∧ children = sharpChildrenTags V := Iff.rfl

theorem sharp_em_ticket_constants_def (V : ZFCModel.{0}) (w z one two eight children : Nat) :
    V.D (fun s => sharpEMTicketConstants V (s w) (s z) (s one) (s two) (s eight) (s children)) :=
  (sharp_em_ticket_omega_def V w).both ((sharp_em_ticket_zero_def V z).both
    ((sharp_em_ticket_tag_def V 1 one).both ((sharp_em_ticket_tag_def V 2 two).both
      ((sharp_em_ticket_tag_def V 8 eight).both (sharp_em_ticket_children_def V children)))))

end IU13B2.Dyadic.InternalTree.Loom
