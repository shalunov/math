import CutPoints1639

/-! The fixed checked divisible group and its Boolean sections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}

structure Canvas (κ : Cardinal.{u}) (B C : Type u) [CompleteBooleanAlgebra B]
    [CommGroup C] where
  small : #C ≤ κ
  D : EqValue B C
  ct : Multiplicative (SmallDivisible κ) →* C
  read : ∀ {q : B}, ⊥ < q → ∀ a b, q ≤ D.eq (ct a) (ct b) → a = b
  localize : ∀ (x : C) (p : B), ⊥ < p → ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ a, q ≤ D.eq x (ct a)
  root : ∀ x : C, ∀ n : ℕ, n ≠ 0 → ∃ y : C, y^n=x
  receive : ∀ (G : Type u) [Group G], #G ≤ κ → ∀ E : EqValue B G,
    (∀ x y, ⊤ ≤ E.eq (x*y) (y*x)) → ∃ f : G →* C, ∀ x y, E.eq x y = D.eq (f x) (f y)

open Abelian
variable (B) (s : G ↪ Slot κ)

def sheet : Fiber κ B where
  A := push (bitHom B) (guestCode s)
  p := ⊤
  valid := by
    have h : bitHom B (groupTest (guestCode s)) = ⊤ := bit_pos (code_group s)
    rw [map_group (bitHom B) (guestCode s)] at h
    exact h.ge
  inhabited := ⟨s 1⟩

theorem raw_point (x : G) :
    ∃ y : (sheet B s).Point, ⊤ ≤ y.val (s x) :=
  (sheet B s).label _ (bit_pos (show (guestCode s).1 (s x) from ⟨x,rfl⟩)).ge

def purePoint : G →* (sheet B s).Point :=
  MonoidHom.mk' (fun x => (raw_point B s x).choose) (by
    intro a b
    apply ((sheet B s).eq_iff _ _).mp
    exact Fiber.common (raw_point B s (a*b)).choose_spec
      ((sheet B s).evaluate (raw_point B s a).choose_spec
        (raw_point B s b).choose_spec
        (bit_pos ((graph_mul s a b (s (a*b))).mpr rfl)).ge))

variable {B s}
theorem pure_read (hq : ⊥ < q) (a b : G)
    (h : q ≤ (sheet B s).congruence.eq (purePoint B s a) (purePoint B s b)) : a = b := by
  have he := (purePoint B s b).only ((sheet B s).transports h
    (le_top.trans (raw_point B s a).choose_spec))
    (le_top.trans (raw_point B s b).choose_spec)
  exact s.injective (same_bit he hq)

theorem pure_cases (x : (sheet B s).Point) (p : B) (hp : ⊥ < p) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ a, q ≤ (sheet B s).congruence.eq x (purePoint B s a) := by
  by_contra hn
  apply hp.not_ge
  refine x.decide le_top fun i r hr hi => ?_
  by_cases ht : (guestCode s).1 i
  · obtain ⟨a,rfl⟩ := ht
    by_cases h : r = ⊥
    · exact h.le
    exact (hn ⟨r,bot_lt_iff_ne_bot.mpr h,hr,a,
      Fiber.common hi (le_top.trans (raw_point B s a).choose_spec)⟩).elim
  exact (hi.trans (x.typed i)).trans_eq (bit_neg ht)

def raw : Multiplicative (SmallDivisible κ) →* Target κ 0 where
  toFun x := Multiplicative.ofAdd ⟨x.toAdd,mem_killedBy.mpr (zero_smul _ _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (B) (s : Target κ 0 ↪ Slot κ)
def constant := (purePoint B s).comp raw
variable {B s}
theorem sheet_read (hq : ⊥ < q) (a b : Multiplicative (SmallDivisible κ))
    (h : q ≤ (sheet B s).congruence.eq (constant B s a) (constant B s b)) : a = b :=
  congrArg (fun y : Target κ 0 => Multiplicative.ofAdd y.toAdd.val)
    (pure_read hq (raw a) (raw b) h)

theorem sheet_cases (x : (sheet B s).Point) (p : B) (hp : ⊥ < p) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ a, q ≤ (sheet B s).congruence.eq x (constant B s a) := by
  obtain ⟨q,hq,he,a,ha⟩ := pure_cases x _ hp
  exact ⟨q,hq,he,Multiplicative.ofAdd a.toAdd.val,ha⟩
end IU1639.NamedGroup.Middle
