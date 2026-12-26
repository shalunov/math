module
public import UnequalAxesFoundationsExact
public import UniformArrayPackingExact
public import JointGroupsUpperBudgetExact

@[expose] public section

universe u
open scoped Cardinal
open Cardinal InvariantsUniversality.MissingColors InvariantsUniversality.UnequalAxes

namespace IU1645
noncomputable section
namespace WeakCoding

/-- A local table at a vertex only needs the tuples in its closed initial segment. -/
abbrev Box {a : Cardinal.{u}} (r : ℕ) (b : Label a) := Fin r → Set.Iic b
abbrev Row (r : ℕ) (a : Cardinal.{u}) := Σ b : Label a, Box r b → Box r b
abbrev Colour (r : ℕ) (a : Cardinal.{u}) := (Fin r → Label a) ⊕ Label a

variable {κ a : Cardinal.{u}} {r : ℕ}

theorem row_bound (hs : κ.IsStrongLimit) (ha : ℵ₀ ≤ a) (hak : a ≤ κ) :
    #(Row r a) ≤ κ := by
  have ht (b : Label a) : #(Box r b → Box r b) ≤ κ := by
    have hbox : #(Box r b) < κ := by
      rw [mk_arrow, lift_uzero, mk_fin, lift_natCast]
      exact small_power_of_strongLimit hs ((mk_Iic_label_lt ha b).trans_le hak)
        ((natCast_lt_aleph0 (n := r)).trans_le hs.aleph0_le)
    rw [mk_arrow, lift_id]
    exact (small_power_of_strongLimit hs hbox hbox).le
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' ((label_card a).trans_le hak) (ciSup_le' ht)).trans_eq
      (Cardinal.mul_eq_self hs.aleph0_le))

theorem has_largest (k : Fin r) (x : Fin r → Label a) : ∃ i, ∀ j, x j ≤ x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x ⟨k, Finset.mem_univ _⟩
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

def expand {b : Label a} (v : Box r b) : Colour r a :=
  Sum.inl (fun j => (v j).val)

/-- Choose one representative at the earliest bound of each nonempty fibre.
    The right summand keeps even unused colours distinct. -/
theorem representatives (k : Fin r) (A : (Fin r → Label a) → Label a) :
    ∃ e : Label a ↪ Colour r a, ∀ (b : Label a) (v : Box r b),
      ∃ w : Box r b, expand w = e (A (fun j => (v j).val)) := by
  classical
  have hex (z : Label a) : ∃ c : Colour r a, Sum.elim A id c = z ∧
      ∀ (b : Label a) (v : Box r b), A (fun j => (v j).val) = z →
        ∃ w : Box r b, expand w = c := by
    by_cases hz : ∃ x, A x = z
    · let S : Set (Label a) := {b | ∃ x, A x = z ∧ ∀ j, x j ≤ b}
      obtain ⟨x, hx⟩ := hz
      obtain ⟨i, hi⟩ := has_largest k x
      have hs : S.Nonempty := ⟨x i, x, hx, hi⟩
      obtain ⟨m, ⟨y, hy, hm⟩, hmin⟩ := wellFounded_lt.has_min S hs
      refine ⟨Sum.inl y, hy, fun b v hv => ?_⟩
      have hmb : m ≤ b :=
        le_of_not_gt (hmin b ⟨fun j => (v j).val, hv, fun j => (v j).property⟩)
      exact ⟨fun j => ⟨y j, (hm j).trans hmb⟩, rfl⟩
    · exact ⟨Sum.inr z, rfl, fun _ v hv => (hz ⟨fun j => (v j).val, hv⟩).elim⟩
  let g (z : Label a) := (hex z).choose
  have hl : Function.LeftInverse (Sum.elim A id) g := fun z => (hex z).choose_spec.1
  exact ⟨⟨g, hl.injective⟩, fun b v => (hex _).choose_spec.2 b v rfl⟩

def read (k : Fin r) (p : Fin r → Row r a) : Colour r a :=
  let h := has_largest k (fun j => (p j).1)
  expand ((p h.choose).2 (fun j => ⟨(p j).1, h.choose_spec j⟩))

/-- A single decoder on the small row type. The selected largest coordinate
    supplies a table containing both the query and its colour representative. -/
theorem read_all (k : Fin r) (A : (Fin r → Label a) → Label a) :
    ∃ (f : Label a → Row r a) (e : Label a ↪ Colour r a),
      ∀ x, read k (fun j => f (x j)) = e (A x) := by
  obtain ⟨e, he⟩ := representatives k A
  let f (b : Label a) : Row r a := ⟨b, fun v => (he b v).choose⟩
  refine ⟨f, e, fun x => ?_⟩
  let h := has_largest k x
  exact (he (x h.choose) (fun j => ⟨x j, h.choose_spec j⟩)).choose_spec

end WeakCoding

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups WeakCoding

/-- The universal weak host itself, with one global injective palette map
    per guest. In fact the coordinate maps may all be chosen equal. -/
theorem weakReceiver {κ a : Cardinal.{u}} (hs : κ.IsStrongLimit) (hk : ℵ₀ ≤ κ)
    (ha : ℵ₀ ≤ a) (hak : a ≤ κ) {r : ℕ} (k : Fin r) :
    ∃ H : Packing.Array r κ (Slot κ), ∀ A : Packing.Array r a (Slot a),
      ∃ (f : Slot a → Slot κ) (e : Slot a ↪ Slot κ),
        ∀ x, H (fun j => f (x j)) = e (A x) := by
  let E : Row r a ↪ Slot κ := toOrdinalSlots (row_bound hs ha hak)
  have hc : #(Colour r a) ≤ κ := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add ((slot_card_power ha r).trans hak)
      ((label_card a).trans_le hak)).trans_eq (Cardinal.add_eq_self hk)
  let C : Colour r a ↪ Slot κ := toOrdinalSlots hc
  let : Nonempty (Row r a) := ⟨⟨zeroSlot ha, id⟩⟩
  let d := Function.invFun E
  have hd (p : Row r a) : d (E p) = p := Function.leftInverse_invFun E.injective p
  refine ⟨fun z => C (WeakCoding.read k (fun j => d (z j))), fun A => ?_⟩
  obtain ⟨f,e,he⟩ := read_all k A
  refine ⟨fun b => E (f b), e.trans C, fun x => ?_⟩
  change C (WeakCoding.read k (fun j => d (E (f (x j))))) = C (e (A x))
  simp only [hd, he]

private theorem number_of_one {X Y : Type u} {R : X → Y → Prop}
    (x : X) (h : CofinalAt R 1) : sInf {q | CofinalAt R q} = 1 := by
  have hmin : sInf {q | CofinalAt R q} ∈ {q | CofinalAt R q} := csInf_mem ⟨1,h⟩
  exact le_antisymm (csInf_le (OrderBot.bddBelow _) h) (cofinalAt_one_le x hmin)

/-- The two ground-model minima from the last sentence of §16.4.5,
    for every infinite guest up through a strong limit host. -/
theorem weakGround {κ a : Cardinal.{u}} (hs : κ.IsStrongLimit) (hk : ℵ₀ ≤ κ)
    (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (r : ℕ) (hr : 2 ≤ r) :
    ArrayNumber r a κ Bitslot.{u} = 1 ∧ WeakArrayNumber r a κ = 1 := by
  let k : Fin r := ⟨0, by omega⟩
  obtain ⟨H,hH⟩ := weakReceiver hs hk ha hak k
  have hw : WeakArrayCover r a κ 1 := by
    refine ⟨{H}, by simp, fun A => ?_⟩
    obtain ⟨f,e,he⟩ := hH A
    exact ⟨H, Set.mem_singleton _, fun _ => f, e, he⟩
  exact ⟨number_of_one (fun _ => ⟨false⟩) (weak_array_to_bits k ha hk hw),
    number_of_one (fun _ => zeroSlot ha) hw⟩

end
end IU1645

#print axioms IU1645.weakReceiver
#print axioms IU1645.weakGround
