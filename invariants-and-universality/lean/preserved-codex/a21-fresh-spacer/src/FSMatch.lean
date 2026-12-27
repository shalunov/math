import IUDecoration

/-! Ordered finite matchings. A deletion is given by the increasing embedding
of the retained positions, even if the same letter occurs at several positions. -/
noncomputable section
namespace ToralAbC.Symbolic.Spacer
open Finset

variable {α : Type} {u v x y : List α} {k a b : ℕ}

structure Match (u v : List α) (k : ℕ) where
  left : Fin k ↪o Fin u.length
  right : Fin k ↪o Fin v.length
  letters : ∀ i, u.get (left i) = v.get (right i)

theorem size_bounds (M : Match u v k) : k ≤ u.length ∧ k ≤ v.length := by
  constructor
  · simpa using Fintype.card_le_of_injective M.left M.left.injective
  · simpa using Fintype.card_le_of_injective M.right M.right.injective

def emptyMatch (u v : List α) : Match u v 0 where
  left := OrderEmbedding.ofStrictMono Fin.elim0 fun i => Fin.elim0 i
  right := OrderEmbedding.ofStrictMono Fin.elim0 fun i => Fin.elim0 i
  letters := fun i => Fin.elim0 i

open scoped Classical in
def best (u v : List α) :=
  Nat.findGreatest (fun i => Nonempty (Match u v i)) u.length

theorem attained (u v : List α) : Nonempty (Match u v (best u v)) := by
  classical
  exact Nat.findGreatest_spec (P := fun i => Nonempty (Match u v i)) (Nat.zero_le u.length) ⟨emptyMatch u v⟩

theorem le_best (M : Match u v k) : k ≤ best u v := by
  classical
  exact Nat.le_findGreatest (size_bounds M).1 (show Nonempty (Match u v k) from ⟨M⟩)

def kept (f : Fin k ↪o Fin b) (e : Fin a ↪o Fin b) :=
  univ.filter fun i => f i ∈ univ.image e

theorem mem_kept (f : Fin k ↪o Fin b) (e : Fin a ↪o Fin b) (i : Fin k) :
    i ∈ kept f e ↔ ∃ j, e j = f i := by
  simp [kept]

theorem side_loss (f : Fin k ↪o Fin b) (e : Fin a ↪o Fin b) :
    k ≤ (kept f e).card + (b - a) := by
  have h : (kept f e)ᶜ.card ≤ (univ.image e)ᶜ.card := by
    apply card_le_card_of_injOn f _ f.injective.injOn
    intro i hi
    show f i ∈ (univ.image e)ᶜ
    exact mem_compl.mpr fun hh => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
  rw [card_compl, card_compl, card_image_of_injective _ e.injective, card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  omega

theorem lift_side (f : Fin k ↪o Fin b) (e : Fin a ↪o Fin b)
    (S : Finset (Fin k)) (h : S ⊆ kept f e) :
    ∃ g : Fin S.card ↪o Fin a, ∀ i, e (g i) = f (S.orderEmbOfFin rfl i) := by
  have hs (i : Fin S.card) := (mem_kept f e _).mp (h (S.orderEmbOfFin_mem rfl i))
  choose g hg using hs
  refine ⟨OrderEmbedding.ofStrictMono g ?_, hg⟩
  intro i j hij
  apply e.lt_iff_lt.mp
  rw [hg, hg]
  exact f.strictMono ((S.orderEmbOfFin rfl).strictMono hij)

def surviving (M : Match u v k) (e : Fin x.length ↪o Fin u.length)
    (d : Fin y.length ↪o Fin v.length) : Finset (Fin k) :=
  kept M.left e ∩ kept M.right d

/-- All and only the pairs whose two positions survived are enumerated in
their original order. The two equations recover both original positions. -/
theorem restrict_pairs (M : Match u v k)
    (e : Fin x.length ↪o Fin u.length) (d : Fin y.length ↪o Fin v.length)
    (he : ∀ i, x.get i = u.get (e i)) (hd : ∀ i, y.get i = v.get (d i)) :
    let S := surviving (x := x) (y := y) M e d
    k ≤ S.card + (u.length - x.length) + (v.length - y.length) ∧
    ∃ N : Match x y S.card, ∀ i,
      e (N.left i) = M.left (S.orderEmbOfFin rfl i) ∧
      d (N.right i) = M.right (S.orderEmbOfFin rfl i) := by
  intro S
  constructor
  · have h₁ := side_loss M.left e
    have h₂ := side_loss M.right d
    have hu := card_le_univ (kept M.left e ∪ kept M.right d)
    rw [Fintype.card_fin] at hu
    have hi := card_inter_add_card_union (kept M.left e) (kept M.right d)
    unfold S surviving
    omega
  · obtain ⟨f, hf⟩ := lift_side M.left e S inter_subset_left
    obtain ⟨g, hg⟩ := lift_side M.right d S inter_subset_right
    refine ⟨⟨f, g, ?_⟩, fun i => ⟨hf i, hg i⟩⟩
    intro i
    rw [he, hd, hf, hg, M.letters]

theorem best_loss (hx : x.Sublist u) (hy : y.Sublist v) :
    best u v ≤ best x y + ((u.length - x.length) + (v.length - y.length)) := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hx
  obtain ⟨d, hd⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hy
  obtain ⟨M⟩ := attained u v
  obtain ⟨bound, N, _⟩ := restrict_pairs M e d he hd
  have h := le_best N
  omega

end ToralAbC.Symbolic.Spacer
