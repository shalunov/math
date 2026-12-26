import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! First-occurrence indexing for two ordered tuples, allowing coincidences across sides. -/

namespace IU321

open Function

/-- The positions are read left to right, with the entire left tuple before the right.
The increasing section picks the earliest occurrence of each output index. -/
structure Pattern (m n : ℕ) where
  k : ℕ
  π : Fin m ⊕ Fin n → Fin k
  onto : Surjective π
  left : Injective (π ∘ Sum.inl)
  right : Injective (π ∘ Sum.inr)
  first : ∃ r : Fin k → Fin (m + n), StrictMono r ∧
    (∀ j, π (finSumFinEquiv.symm (r j)) = j) ∧
    ∀ i, r (π i) ≤ finSumFinEquiv i

instance (m n : ℕ) : Countable (Pattern m n) := by
  let code : Pattern m n → Σ k : ℕ, (Fin m ⊕ Fin n → Fin k) := fun p => ⟨p.k, p.π⟩
  have h : Injective code := by
    intro a b hab
    cases a
    cases b
    cases hab
    rfl
  exact h.countable

/-- Sort the subset of positions that are least in their own fiber. -/
private theorem firstRepresentatives {d : ℕ} {Z : Type*} (w : Fin d → Z) :
    ∃ (k : ℕ) (r : Fin k → Fin d), StrictMono r ∧ Injective (w ∘ r) ∧
      ∀ i, ∃ j, w (r j) = w i ∧ r j ≤ i := by
  classical
  let R := {a : Fin d // ∀ b, w b = w a → a ≤ b}
  let e := monoEquivOfFin R rfl
  refine ⟨Fintype.card R, fun j => (e j).val, fun _ _ h => e.strictMono h, ?_, ?_⟩
  · intro a b hab
    apply e.injective
    exact Subtype.ext (le_antisymm ((e a).property _ hab.symm) ((e b).property _ hab))
  · intro i
    let s := Finset.univ.filter fun a => w a = w i
    have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    let a := s.min' ⟨i, hi⟩
    have ha : w a = w i := (Finset.mem_filter.mp (s.min'_mem ⟨i, hi⟩)).2
    have hleast (b) (hb : w b = w a) : a ≤ b :=
      s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.trans ha⟩)
    obtain ⟨j, hj⟩ := e.surjective ⟨a, hleast⟩
    refine ⟨j, ?_⟩
    change w (e j).val = w i ∧ (e j).val ≤ i
    rw [hj]
    exact ⟨ha, hleast i ha.symm⟩

/-- Tuples with the same equality kernel admit a common pattern. Neither the domain
nor the target is assumed inhabited. -/
theorem compress {m n : ℕ} {Z : Type*} (u v : Fin m ⊕ Fin n → Z)
    (hl : Injective (u ∘ Sum.inl)) (hr : Injective (u ∘ Sum.inr))
    (h : ∀ a b, u a = u b ↔ v a = v b) :
    ∃ (p : Pattern m n) (x y : Fin p.k ↪ Z), u = x ∘ p.π ∧ v = y ∘ p.π := by
  let b : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  obtain ⟨k, r, hmono, hinj, hrep⟩ := firstRepresentatives (u ∘ b.symm)
  let a := b.symm ∘ r
  let π := fun i => (hrep (b i)).choose
  have hu (i) : u (a (π i)) = u i :=
    (hrep (b i)).choose_spec.1.trans (congrArg u (b.symm_apply_apply i))
  have hsec (j) : π (a j) = j := hinj (hu (a j))
  have hker {i j} (hij : π i = π j) : u i = u j :=
    (hu i).symm.trans ((congrArg (u ∘ a) hij).trans (hu j))
  let p : Pattern m n :=
    { k := k
      π := π
      onto := fun j => ⟨a j, hsec j⟩
      left := fun _ _ hij => hl (hker hij)
      right := fun _ _ hij => hr (hker hij)
      first := ⟨r, hmono, hsec, fun i => (hrep (b i)).choose_spec.2⟩ }
  exact ⟨p, ⟨u ∘ a, hinj⟩, ⟨v ∘ a, fun _ _ hij => hinj ((h _ _).mpr hij)⟩,
    funext fun i => (hu i).symm, funext fun i => ((h _ _).mp (hu i)).symm⟩

end IU321
