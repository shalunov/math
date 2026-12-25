import Matched
import Mathlib.SetTheory.Ordinal.Rank

/-! §3.6.1. Equality tests on matched tuples and comparison with the subtree rank. -/
open FirstOrder
namespace SingleRows
variable {L : Language.{0,0}} {M N : L.Structure ℕ} {ξ η : Ordinal.{0}} {s : Node}

/-- Equality of types. The extension tests include repetitions, even though a
    child of the comparison tree must add a fresh pair. -/
noncomputable def Agree (M N : L.Structure ℕ) : Ordinal.{0} → Node → Prop :=
  wellFounded_lt.fix fun ξ recTest s =>
    Atomic M N s ∧ ∀ η : Set.Iio ξ,
      (∀ x : ℕ, ∃ y : ℕ, recTest η.val η.property ((x, y) :: s)) ∧
      (∀ y : ℕ, ∃ x : ℕ, recTest η.val η.property ((x, y) :: s))

theorem agree_iff (M N : L.Structure ℕ) (ξ : Ordinal.{0}) (s : Node) :
    Agree M N ξ s ↔ Atomic M N s ∧ ∀ η : Set.Iio ξ,
      (∀ x : ℕ, ∃ y : ℕ, Agree M N η.val ((x, y) :: s)) ∧
      (∀ y : ℕ, ∃ x : ℕ, Agree M N η.val ((x, y) :: s)) := by
  unfold Agree
  rw [WellFounded.fix_eq]

theorem Agree.atomic (h : Agree M N ξ s) : Atomic M N s :=
  ((agree_iff ..).mp h).1

theorem Agree.mono (h : Agree M N ξ s) (e : η ≤ ξ) : Agree M N η s :=
  (agree_iff ..).mpr ⟨h.atomic, fun β =>
    ((agree_iff ..).mp h).2 ⟨β.val, lt_of_lt_of_le β.property e⟩⟩

theorem agree_zero : Agree M N 0 s ↔ Atomic M N s :=
  ⟨Agree.atomic, fun h => (agree_iff ..).mpr ⟨h, fun η =>
    (not_lt_of_ge (show 0 ≤ η.val from bot_le) η.property).elim⟩⟩

theorem agree_succ : Agree M N (Order.succ ξ) s ↔ Agree M N ξ s ∧
    (∀ x : ℕ, ∃ y : ℕ, Agree M N ξ ((x, y) :: s)) ∧
    (∀ y : ℕ, ∃ x : ℕ, Agree M N ξ ((x, y) :: s)) := by
  refine ⟨fun h => ⟨h.mono (Order.lt_succ ξ).le,
    ((agree_iff ..).mp h).2 ⟨ξ, Order.lt_succ ξ⟩⟩, ?_⟩
  rintro ⟨h, forth, back⟩
  refine (agree_iff ..).mpr ⟨h.atomic, fun β => ?_⟩
  have le : β.val ≤ ξ := Order.lt_succ_iff.mp β.property
  exact ⟨fun x => (forth x).imp fun _ e => e.mono le,
    fun y => (back y).imp fun _ e => e.mono le⟩

theorem agree_limit (lim : Order.IsSuccLimit ξ) :
    Agree M N ξ s ↔ ∀ η < ξ, Agree M N η s := by
  refine ⟨fun h _ e => h.mono e.le, fun h => ?_⟩
  refine (agree_iff ..).mpr ⟨(h 0 lim.pos).atomic, fun β => ?_⟩
  exact (agree_succ.mp (h _ (lim.succ_lt β.property))).2

/-- The extension chosen by the actual parity rule still passes the earlier test. -/
theorem Agree.child (h : Agree M N ξ s) (hs : Legal M N s) (lt : η < ξ) :
    ∃ t, Child M N t s ∧ Agree M N η t := by
  obtain ⟨forth, back⟩ := ((agree_iff ..).mp h).2 ⟨η, lt⟩
  by_cases even : s.length % 2 = 0
  · obtain ⟨y, e⟩ := forth (mex (s.map Prod.fst))
    exact ⟨_, child_cons hs e.atomic (by simp [even]), e⟩
  · obtain ⟨x, e⟩ := back (mex (s.map Prod.snd))
    exact ⟨_, child_cons hs e.atomic (by simp [even]), e⟩

/-- Local comparison needs accessibility only at the tuple under test. -/
theorem Agree.le_rank (h : Agree M N ξ s) (hs : Legal M N s)
    (ha : Acc (Child M N) s) : ξ ≤ ha.rank := by
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind ξ ih =>
    by_contra! lt
    obtain ⟨t, e, ht⟩ := h.child hs lt
    exact (ha.rank_lt_of_rel e).not_ge (ih _ lt ht (child_legal e) (ha.inv e))

theorem countable_rank_Iic {α : Type} [Countable α] {r : α → α → Prop} {a : α}
    (h : Acc r a) : (Set.Iic h.rank).Countable := by
  refine (Set.countable_range (fun b : {b // Acc r b} => b.property.rank)).mono ?_
  intro ξ le
  obtain ⟨b, hb, e⟩ := h.mem_range_rank_of_le le
  exact ⟨⟨b, hb⟩, e⟩

theorem rank_countable (h : Acc (Child M N) s) : (Set.Iic h.rank).Countable :=
  countable_rank_Iic h

end SingleRows
