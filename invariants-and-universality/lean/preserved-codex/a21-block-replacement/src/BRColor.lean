import BRGrid

/-! Greedy coloring in pair order. At each step every earlier conflict
lies in a single row or a single column, including earlier pairs in the
current cell. Thus no more than L-1 colors can have been forbidden. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

namespace Grid
variable {k n m L : ℕ} (G : Grid k n m)

def conflicts (i j : Fin k) := G.row i = G.row j ∨ G.col i = G.col j

theorem one_side (j : Fin k) (s : Finset (Fin k)) (prev : ∀ i ∈ s, i < j)
    (hits : ∀ i ∈ s, G.conflicts i j) :
    (∀ i ∈ s, G.row i = G.row j) ∨ (∀ i ∈ s, G.col i = G.col j) := by
  by_contra! h
  obtain ⟨⟨i, hi, ri⟩, u, hu, cu⟩ := h
  have ci := (hits i hi).resolve_left ri
  have ru := (hits u hu).resolve_right cu
  rcases le_total i u with hle | hle
  · exact cu (le_antisymm (G.cols (prev u hu).le) (ci ▸ G.cols hle))
  · exact ri (le_antisymm (G.rows (prev i hi).le) (ru ▸ G.rows hle))

def Proper (s : Finset (Fin k)) (f : Fin k → Fin L) :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → f i = f j → G.row i < G.row j ∧ G.col i < G.col j

theorem coloring (hL : 0 < L)
    (hr : ∀ (s : Finset (Fin k)) r, (∀ i ∈ s, G.row i = r) → s.card ≤ L)
    (hc : ∀ (s : Finset (Fin k)) r, (∀ i ∈ s, G.col i = r) → s.card ≤ L)
    (s : Finset (Fin k)) : ∃ f : Fin k → Fin L, G.Proper s f := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => ⟨0, hL⟩, by simp [Proper]⟩
  | insert j s prev ih =>
    obtain ⟨f, good⟩ := ih
    let bad := s.filter (fun i => G.conflicts i j)
    have earlier (i) (hi : i ∈ bad) := prev i (mem_filter.mp hi).1
    have hj : j ∉ bad := fun h => (earlier j h).false
    have cap : (insert j bad).card ≤ L := by
      rcases G.one_side j bad earlier (fun _ h => (mem_filter.mp h).2) with r | c
      · apply hr _ (G.row j)
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rfl
        · exact r i hi
      · apply hc _ (G.col j)
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rfl
        · exact c i hi
    rw [card_insert_of_notMem hj] at cap
    have small : (bad.image f).card < (univ : Finset (Fin L)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le cap
    obtain ⟨c, _, free⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨fun i => if i = j then c else f i, ?_⟩
    intro i hi u hu hlt he
    have huj : u ≤ j := (mem_insert.mp hu).elim (fun h => h.le) (fun h => (prev _ h).le)
    have hij := hlt.trans_le huj
    have his := (mem_insert.mp hi).resolve_left hij.ne
    dsimp only at he
    rw [ite_eq_right hij.ne] at he
    by_cases eq : u = j
    · subst u
      rw [ite_eq_left rfl] at he
      have dis : ¬ G.conflicts i j := fun h => free (mem_image.mpr
        ⟨i, mem_filter.mpr ⟨his, h⟩, he⟩)
      exact ⟨lt_of_le_of_ne (G.rows hlt.le) (fun h => dis (.inl h)),
        lt_of_le_of_ne (G.cols hlt.le) (fun h => dis (.inr h))⟩
    · rw [ite_eq_right eq] at he
      exact good i his u ((mem_insert.mp hu).resolve_left eq) hlt he

variable {A : Type} {x y : List A}

theorem color_match (H : Grid k x.length y.length) {s : Finset (Fin k)}
    {f : Fin k → Fin L} (hf : H.Proper s f)
    (he : ∀ i ∈ s, x.get (H.row i) = y.get (H.col i)) (c : Fin L) :
    Nonempty (Match x y (s.filter (fun i => f i = c)).card) := by
  let t := s.filter (fun i => f i = c)
  let e := t.orderEmbOfFin rfl
  have mem (i) : e i ∈ s ∧ f (e i) = c := mem_filter.mp (t.orderEmbOfFin_mem rfl i)
  have ordered' {i j} (h : i < j) := hf _ (mem i).1 _ (mem j).1 (e.strictMono h)
    ((mem i).2.trans (mem j).2.symm)
  exact ⟨⟨OrderEmbedding.ofStrictMono (fun i => H.row (e i)) (fun _ _ h => (ordered' h).1),
    OrderEmbedding.ofStrictMono (fun i => H.col (e i)) (fun _ _ h => (ordered' h).2),
    fun i => he _ (mem i).1⟩⟩

theorem color_bound (H : Grid k x.length y.length) {s : Finset (Fin k)}
    {f : Fin k → Fin L} (hf : H.Proper s f)
    (he : ∀ i ∈ s, x.get (H.row i) = y.get (H.col i)) :
    s.card ≤ L * best x y := by
  have h (c : Fin L) : (s.filter (fun i => f i = c)).card ≤ best x y := by
    obtain ⟨M⟩ := H.color_match hf he c
    exact le_best M
  have eq : s.card = ∑ c : Fin L, (s.filter (fun i => f i = c)).card := by
    rw [sum_card_fiberwise_eq_card_filter]; simp
  rw [eq]
  exact (sum_le_sum (s := univ) (fun c _ => h c)).trans_eq (by simp)

end Grid
end ToralAbC.Symbolic.Replacement
