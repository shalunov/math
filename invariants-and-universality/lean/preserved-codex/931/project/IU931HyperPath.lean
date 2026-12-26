import IU931HyperGlue

/-! Successive variable-arity extensions give a single continuous map
with one fixed admissible arity at each birth. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open HKLTerminal (Baire)
open Function

universe u

theorem hyper_path {X : Type u} [TopologicalSpace X] [T2Space X]
    (v : Baire → X) (e : ℕ → ℕ → Baire → ℕ → X)
    (cv : Continuous v) (ce : ∀ m r, Continuous (e m r))
    (s : ℕ → Baire) (B : Set X) (ok : ℕ → ℕ → Prop) (start : ∃ z, v z ∈ B)
    (grow : ∀ a n p q, hyperConfig v e (treeBranch s) a n p q B →
      ∃ r, ok n r ∧ ∃ p' q',
        hyperConfig v e (treeBranch s) (update a n r) (n+1) p' q' B ∧
        (∀ x j, j < n → p' x j = p x j) ∧
        ∀ m < n, ∀ x j, j < n → q' m x j = q m x j) :
    ∃ (a : ℕ → ℕ) (φ : Baire → X), Continuous φ ∧ (∀ m, ok m (a m)) ∧
      (∀ (x y : Baire), (∀ j, x j % (a j + 2) = y j % (a j + 2)) → φ x = φ y) ∧
      ∀ m x, (fun i => φ (treeBranch s m i x)) ∈ Set.range (e m (a m)) := by
  let T (n : ℕ) := {d : (ℕ → ℕ) × (Baire → Baire) × (ℕ → Baire → Baire) //
    hyperConfig v e (treeBranch s) d.1 n d.2.1 d.2.2 B}
  obtain ⟨z, hz⟩ := start
  let root : T 0 := ⟨(fun _ => 0, fun _ => z, fun _ _ => z), fun _ _ _ => rfl,
    fun _ h => (Nat.not_lt_zero _ h).elim, fun _ => hz, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have step (n : ℕ) (d : T n) : ∃ w : T (n+1),
      ok n (w.val.1 n) ∧ (∀ m < n, w.val.1 m = d.val.1 m) ∧
      (∀ x j, j < n → w.val.2.1 x j = d.val.2.1 x j) ∧
      ∀ m < n, ∀ x j, j < n → w.val.2.2 m x j = d.val.2.2 m x j := by
    obtain ⟨r, hr, p, q, conf, vp, wq⟩ := grow _ n _ _ d.property
    refine ⟨⟨(update d.val.1 n r, p, q), conf⟩, ?_, ?_, vp, wq⟩
    · change ok n (update d.val.1 n r n)
      rwa [update_self]
    · exact fun _ hm => update_of_ne hm.ne _ _
  choose next spec using step
  let d : ∀ n, T n := Nat.rec (motive := T) root next
  let a (m : ℕ) := (d (m+1)).val.1 m
  let p (n : ℕ) := (d n).val.2.1
  let q (n : ℕ) := (d n).val.2.2
  have stable (m n : ℕ) (hm : m < n) : (d n).val.1 m = a m := by
    change m+1 ≤ n at hm
    induction n, hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((spec n (d n)).2.1 m hn).trans ih
  have ed (n m : ℕ) (hm : m < n) (x : Baire) (i : ℕ) :
      e m (a m) (q n m x) i = v (p n (treeBranch s m i x)) := by
    rw [← stable m n hm]
    exact (d n).property.2.2.2 m hm x i
  obtain ⟨φ,cφ,cong,edges⟩ := hyper_limit v e cv ce a s p q
    (fun n => (d n).property.1.continuous)
    (fun n => (spec n (d n)).2.2.1) (fun n => (spec n (d n)).2.2.2) ed
  refine ⟨a,φ,cφ,fun m => (spec m (d m)).1,?_,edges⟩
  intro x y eq
  refine cong x y fun n => (d n).property.1 x y ?_
  intro j hj
  rw [stable j n hj]
  exact eq j

end InvariantsUniversality.ProductsAndOrbit931
