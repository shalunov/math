import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! §15.12.4. Finite Boolean combinations of rectangle-completing
relations have a uniform finite bound on strict order patterns. -/

namespace InvariantsUniversality.ResidualDetector.AtomicTest

private theorem large_fiber {C : Type} [Fintype C] {N m : ℕ}
    (s : Finset (Fin N)) (f : Fin N → C) (hs : Fintype.card C * m < s.card) :
    ∃ t ⊆ s, m < t.card ∧ ∃ q, ∀ x ∈ t, f x = q := by
  classical
  suffices ∃ q, m < (s.filter (fun x => f x = q)).card by
    obtain ⟨q,hq⟩ := this
    exact ⟨_,Finset.filter_subset _ _,hq,q,fun _ h => (Finset.mem_filter.mp h).2⟩
  by_contra h
  apply hs.not_ge
  calc
    s.card = ∑ q : C, (s.filter (fun x => f x = q)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _q : C, m := Finset.sum_le_sum fun q _ => le_of_not_gt (fun hq => h ⟨q,hq⟩)
    _ = Fintype.card C * m := by simp

/-- Repeatedly take the least point and keep one large color class
of its later neighbors. Each retained row has a fixed color to its right. -/
private theorem constant_rows (C : Type) [Fintype C] [Inhabited C] (m : ℕ) :
    ∃ n : ℕ, ∀ (N : ℕ) (f : Fin N → Fin N → C) (s : Finset (Fin N)), n ≤ s.card →
      ∃ t ⊆ s, m ≤ t.card ∧ ∃ g : Fin N → C,
        ∀ a ∈ t, ∀ b ∈ t, a < b → f a b = g a := by
  induction m with
  | zero =>
    exact ⟨0, fun _ _ s _ => ⟨∅,Finset.empty_subset s,le_rfl,fun _ => default,by simp⟩⟩
  | succ m ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨Fintype.card C * n + 2, ?_⟩
    intro N f s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let a := s.min' hne
    have ha : a ∈ s := s.min'_mem hne
    have he : Fintype.card C * n < (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨u,hu,hnu,q,hq⟩ := large_fiber (s.erase a) (f a) he
    obtain ⟨t,ht,hmt,g,hg⟩ := hn N f u hnu.le
    have hs' : t ⊆ s := fun _ h => (Finset.mem_erase.mp (hu (ht h))).2
    have hne' : ∀ x ∈ t, x ≠ a := fun _ h => (Finset.mem_erase.mp (hu (ht h))).1
    refine ⟨insert a t,Finset.insert_subset ha hs',?_,fun x => if x = a then q else g x,?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hne' a h rfl)]
      exact Nat.succ_le_succ hmt
    intro x hx y hy hxy
    have hy' : y ∈ t := (Finset.mem_insert.mp hy).resolve_left (by
      intro e
      subst y
      exact hxy.not_ge (s.min'_le x (Finset.insert_subset ha hs' hx)))
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simpa using hq y (ht hy')
    · simpa only [ite_eq_right (hne' x hx')] using hg x hx' y hy' hxy

/-- The four-point case of finite Ramsey for pairs. -/
private theorem four_points (C : Type) [Fintype C] [Inhabited C] :
    ∃ n : ℕ, ∀ f : Fin n → Fin n → C, ∃ (e : Fin 4 ↪o Fin n) (q : C),
      ∀ a b, a < b → f (e a) (e b) = q := by
  obtain ⟨n,hn⟩ := constant_rows C (Fintype.card C * 3 + 1)
  refine ⟨n,?_⟩
  intro f
  obtain ⟨t,_,ht,g,hg⟩ := hn n f Finset.univ (by simp)
  obtain ⟨u,hu,hu4,q,hq⟩ := large_fiber t g (m := 3) ht
  obtain ⟨v,hv,h4⟩ := Finset.exists_subset_card_eq (show 4 ≤ u.card from hu4)
  let e := v.orderEmbOfFin h4
  have mem (i : Fin 4) : e i ∈ u := hv (v.orderEmbOfFin_mem h4 i)
  exact ⟨e,q,fun a b hab =>
    (hg _ (hu (mem a)) _ (hu (mem b)) (e.strictMono hab)).trans (hq _ (mem a))⟩

/-- A finite truth vector of coset tests cannot determine a strict
order of arbitrary length. Both orientations are colored together. -/
theorem no_order_bound (k : ℕ) :
    ∃ n : ℕ, ∀ R : Fin k → Fin n → Fin n → Prop,
      (∀ i a b c d, R i a c → R i b c → R i b d → R i a d) →
      (∀ a b c d : Fin n, (∀ i, R i a b ↔ R i c d) → (a < b ↔ c < d)) → False := by
  classical
  obtain ⟨n,hn⟩ := four_points (Fin k → Prop × Prop)
  refine ⟨n,?_⟩
  intro R rect read
  obtain ⟨e,q,hq⟩ := hn (fun a b i => (R i a b, R i b a))
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  apply h12.not_gt
  apply (read (e 1) (e 2) (e 2) (e 1) ?_).mp h12
  intro i
  have up (a b : Fin 4) (h : a < b) : R i (e a) (e b) ↔ (q i).1 :=
    (congrArg Prod.fst (congrFun (hq a b h) i)).to_iff
  have down (a b : Fin 4) (h : a < b) : R i (e b) (e a) ↔ (q i).2 :=
    (congrArg Prod.snd (congrFun (hq a b h) i)).to_iff
  constructor
  · intro h
    have h' := (up 1 2 (by decide)).mp h
    exact rect i (e 2) (e 0) (e 3) (e 1)
      ((up 2 3 (by decide)).mpr h') ((up 0 3 (by decide)).mpr h')
      ((up 0 1 (by decide)).mpr h')
  · intro h
    have h' := (down 1 2 (by decide)).mp h
    exact rect i (e 1) (e 3) (e 0) (e 2)
      ((down 0 1 (by decide)).mpr h') ((down 0 3 (by decide)).mpr h')
      ((down 2 3 (by decide)).mpr h')

#print axioms large_fiber
#print axioms constant_rows
#print axioms four_points
#print axioms no_order_bound
end InvariantsUniversality.ResidualDetector.AtomicTest
