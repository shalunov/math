import WordCode1639
import IU156Counting

/-! §16.3.9. At a bounded stage, one needs just the carrier and multiplication
graph of a guest, and the real coding the equations. -/
set_option autoImplicit false
set_option warningAsError true

open IU.Root.Ch17.JointGroups.Boundary IU.Root.Packing
universe u
namespace IU1639

abbrev GuestCode (κ : Cardinal.{u}) :=
  Set (Slot κ) × Set (Slot κ × Slot κ × Slot κ)

variable {κ : Cardinal.{u}} {G H : Type u} [Group G] [Group H]

def guestCode (s : G ↪ Slot κ) : GuestCode κ :=
  (Set.range s, Presentations.graph s (· * ·))

/-- Equality of presentations identifies both carrier and multiplication,
and gives a genuine group isomorphism respecting the ordinal labels. -/
theorem guest_equiv {s : G ↪ Slot κ} {t : H ↪ Slot κ} (h : guestCode s = guestCode t) :
    ∃ e : G ≃* H, ∀ x, t (e x) = s x := by
  have hr : Set.range s = Set.range t := congrArg Prod.fst h
  let e : G ≃ H := (Equiv.ofInjective s s.injective).trans
    ((Set.equivOfEq hr).trans (Equiv.ofInjective t t.injective).symm)
  have he (x : G) : t (e x) = s x := Equiv.apply_ofInjective_symm t.injective
    ((Set.equivOfEq hr) (Equiv.ofInjective s s.injective x))
  have hm : ∀ x y, e (x * y) = e x * e y :=
    Presentations.graph_map (s := s) (t := t) (f := (· * ·)) (g := (· * ·))
      e.toEmbedding he (congrArg Prod.snd h)
  exact ⟨⟨e, hm⟩, he⟩

theorem graph_one (s : G ↪ Slot κ) (z : Slot κ) :
    (z, z, z) ∈ (guestCode s).2 ↔ z = s 1 := by
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    change (s x, s y, s (x * y)) = (z, z, z) at h
    simp only [Prod.mk.injEq] at h
    have hx : x = 1 := mul_right_cancel
      ((s.injective (h.2.2.trans h.2.1.symm)).trans (one_mul y).symm)
    exact h.1.symm.trans (congrArg s hx)
  · rintro rfl
    exact ⟨(1, 1), by simp⟩

theorem graph_inv (s : G ↪ Slot κ) (x : G) (z : Slot κ) :
    (s x, z, s 1) ∈ (guestCode s).2 ↔ z = s x⁻¹ := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    change (s a, s b, s (a * b)) = (s x, z, s 1) at h
    simp only [Prod.mk.injEq] at h
    have ha := s.injective h.1
    subst a
    have hb : b = x⁻¹ := mul_left_cancel
      ((s.injective h.2.2).trans (mul_inv_cancel x).symm)
    exact h.2.1.symm.trans (congrArg s hb)
  · rintro rfl
    exact ⟨(x, x⁻¹), by simp⟩

theorem graph_mul (s : G ↪ Slot κ) (x y : G) (z : Slot κ) :
    (s x, s y, z) ∈ (guestCode s).2 ↔ z = s (x * y) := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    change (s a, s b, s (a * b)) = (s x, s y, z) at h
    simp only [Prod.mk.injEq] at h
    have ha := s.injective h.1
    have hb := s.injective h.2.1
    subst a b
    exact h.2.2.symm
  · rintro rfl
    exact ⟨(x, y), rfl⟩

/-- Read a word directly in a multiplication graph. The identity is the unique
idempotent, and a right inverse is the unique solution of a product equation. -/
def readWord (D : GuestCode κ) {n : ℕ} (v : Fin n → Slot κ) : GroupWord → Slot κ → Prop
  | .one, z => (z, z, z) ∈ D.2
  | .var i, z => ∃ hi : i < n, z = v ⟨i, hi⟩
  | .inv p, z => ∃ a, readWord D v p a ∧ ∃ e, (e, e, e) ∈ D.2 ∧ (a, z, e) ∈ D.2
  | .mul p q, z => ∃ a, readWord D v p a ∧ ∃ b, readWord D v q b ∧ (a, b, z) ∈ D.2

theorem readWord_iff (s : G ↪ Slot κ) {n : ℕ} {x : Fin n → G} {v : Fin n → Slot κ}
    (hv : ∀ i, s (x i) = v i) (p : GroupWord) (hp : arity p ≤ n) (z : Slot κ) :
    readWord (guestCode s) v p z ↔ z = s (p.eval (extendTuple x)) := by
  induction p generalizing z with
  | one => exact graph_one s z
  | var i =>
    have hi : i < n := hp
    simp [readWord, GroupWord.eval, extendTuple, hi, hv]
  | inv p ih =>
    simp only [readWord, GroupWord.eval, ih hp, graph_one, exists_eq_left, graph_inv]
  | mul p q ihp ihq =>
    obtain ⟨hp, hq⟩ := max_le_iff.mp (show max (arity p) (arity q) ≤ n from hp)
    simp only [readWord, GroupWord.eval, ihp hp, ihq hq, exists_eq_left, graph_mul]

/-- A test involving only the two codes, natural numbers, ordinal slots and
finite tuples of slots. It never quantifies over arbitrary countable assignments. -/
def codedModels (R : Set ℕ) (D : GuestCode κ) : Prop :=
  ∀ e, equationCode e ∈ R → ∀ v : Fin (equationArity e) → Slot κ, (∀ i, v i ∈ D.1) →
    ∃ z, readWord D v e.1 z ∧ readWord D v e.2 z

theorem codedModels_iff (E : Set (GroupWord × GroupWord)) (s : G ↪ Slot κ) :
    codedModels (encode E) (guestCode s) ↔ GroupModels E G := by
  rw [models_iff_finite]
  constructor
  · intro h e he x
    obtain ⟨z, hp, hq⟩ := h e he (fun i => s (x i)) (fun i => ⟨x i, rfl⟩)
    have read := readWord_iff s (x := x) (v := fun i => s (x i)) (fun i => rfl)
    exact s.injective (((read e.1 (le_max_left _ _) z).mp hp).symm.trans
      ((read e.2 (le_max_right _ _) z).mp hq))
  · intro h e he v hv
    change ∀ i, ∃ g, s g = v i at hv
    choose x hx using hv
    refine ⟨s (e.1.eval (extendTuple x)), (readWord_iff s hx e.1 (le_max_left _ _) _).mpr rfl,
      (readWord_iff s hx e.2 (le_max_right _ _) _).mpr (congrArg s (h e he x))⟩

/-- Any two readings of the same pair of codes agree on satisfaction. -/
theorem guest_models {E F : Set (GroupWord × GroupWord)} {s : G ↪ Slot κ} {t : H ↪ Slot κ}
    (he : encode E = encode F) (h : guestCode s = guestCode t) :
    GroupModels E G ↔ GroupModels F H := by
  rw [← codedModels_iff E s, ← codedModels_iff F t, he, h]

end IU1639
#print axioms IU1639.guest_equiv
#print axioms IU1639.graph_one
#print axioms IU1639.graph_inv
#print axioms IU1639.graph_mul
#print axioms IU1639.readWord_iff
#print axioms IU1639.codedModels_iff
#print axioms IU1639.guest_models
