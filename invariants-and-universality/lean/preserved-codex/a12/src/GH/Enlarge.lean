import GH.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace GH
variable {X : Type*} (G : SimpleGraph X) (A B : ℕ → ℕ) (W : ℕ → Set X)

def S (a : ℕ) (D Y : Set X) : Set X :=
  Y ∪ {v | ∃ w ∈ Y, F G (2*a) (thick G (2*a) D) v w}

def enlarge (p : ℕ) : ℕ → Set X → Set X
  | 0, Y => Y
  | i+1, Y => enlarge p i (if i%2 = p then S G (A i) (W i) Y else Y)

def U (j : ℕ) := enlarge G A W (j%2) j (W j)
def cost (p n : ℕ) := ∑ i ∈ Finset.range n, if i%2 = p then 4*A i + B i else 0

lemma subset_enlarge (p n : ℕ) (Y : Set X) : Y ⊆ enlarge G A W p n Y := by
  induction n generalizing Y with
  | zero => exact Set.Subset.refl _
  | succ n ih =>
    rw [enlarge]
    split
    · exact Set.Subset.trans Set.subset_union_left (ih _)
    · exact ih _

lemma subset_U (j : ℕ) : W j ⊆ U G A W j := subset_enlarge G A W _ _ _

variable {G A B W} {r : ℕ}

lemma movement (bd : ∀ i, Bound G (6*A i) (W i) (B i)) (p n : ℕ) (Y : Set X) :
    enlarge G A W p n Y ⊆ thick G (cost A B p n) Y := by
  induction n generalizing Y with
  | zero => exact fun v hv => ⟨v, hv, near_self G _ v⟩
  | succ n ih =>
    rw [enlarge, cost, Finset.sum_range_succ]
    split
    · intro v hv
      obtain ⟨w, hw, d⟩ := ih _ hv
      rcases hw with h | ⟨u, hu, f⟩
      · exact ⟨w, h, near_mono d (Nat.le_add_right _ _)⟩
      · have e := thick_bound (bd n) (by omega : 2*A n + 2*A n + 2*A n ≤ 6*A n) f
        exact ⟨u, hu, near_add d (near_mono e (by omega))⟩
    · rw [add_zero]
      exact ih _

lemma factor {i j : ℕ} (lt : i < j) (p : ℕ) (hp : i%2 = p) (Y : Set X) :
    ∃ D, enlarge G A W p j Y = enlarge G A W p i (S G (A i) (W i) D) := by
  induction j generalizing Y with
  | zero => omega
  | succ j ih =>
    rw [enlarge]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left hp]
      exact ⟨Y, rfl⟩
    · exact ih (by omega) _

theorem enlargement (sum : ∀ j, A j = 4*r + ∑ i ∈ Finset.range j,
      if i%2 = j%2 then 4*A i + B i else 0) (bd : ∀ i, Bound G (6*A i) (W i) (B i)) :
    (∀ i, ∃ b, Bound G (4*r) (U G A W i) b) ∧
    (∀ i j, i < j → i%2 = j%2 → ∀ v ∈ U G A W i,
      (∀ w, Near G (4*r) v w → w ∈ U G A W j) ∨ (∀ w, Near G (4*r) v w → w ∉ U G A W j)) := by
  have h (i) : A i = 4*r + cost A B (i%2) i := sum i
  constructor
  · intro i
    have e := h i
    have b := thick_bound (bd i) (by omega : cost A B (i%2) i + 4*r + cost A B (i%2) i ≤ 6*A i)
    exact ⟨_, fun _ _ q => b (q.mono (movement bd _ _ _) le_rfl)⟩
  intro i j lt hp v hv
  have e := h i
  obtain ⟨z, hz, dv⟩ := movement bd (i%2) i (W i) hv
  obtain ⟨D, he⟩ := factor (G := G) (A := A) (W := W) lt (i%2) rfl (W j)
  unfold U
  rw [← hp, he]
  by_cases hit : ∃ y, Near G (4*r) v y ∧ y ∈ enlarge G A W (i%2) i (S G (A i) (W i) D)
  · obtain ⟨y, dy, hy⟩ := hit
    obtain ⟨u, hu, du⟩ := movement bd _ _ _ hy
    left
    intro w dw
    apply subset_enlarge
    have hw : w ∈ thick G (2*A i) (W i) :=
      ⟨z, hz, near_mono (near_add (near_symm dw) dv) (by omega)⟩
    have hu' : u ∈ thick G (2*A i) (W i) :=
      ⟨z, hz, near_mono (near_add (near_symm du) (near_add (near_symm dy) dv)) (by omega)⟩
    have q : F G (2*A i) (thick G (2*A i) (W i)) w u :=
      .step (.start hw) (near_mono (near_add (near_symm dw) (near_add dy du)) (by omega)) hu'
    rcases hu with hu | ⟨t, ht, f⟩
    · exact .inr ⟨u, hu, q⟩
    · exact .inr ⟨t, ht, q.trans f⟩
  · exact .inr fun w d hw => hit ⟨w, d, hw⟩

end GH
