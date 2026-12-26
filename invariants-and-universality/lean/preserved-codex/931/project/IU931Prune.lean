import AnalyticHull

/-! Countable simultaneous pruning for the indexed coloring dichotomy. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set MeasureTheory HKLColoring

universe u
variable {X : Type u} [MeasurableSpace X]

def IndexColor (R : ℕ → ℕ → Set (X × X)) : Prop :=
  ∃ (B : ℕ → Set X) (c : ℕ → ℕ → X → ℕ),
    (∀ i, MeasurableSet (B i)) ∧ (∀ x, ∃ i, x ∈ B i) ∧ (∀ i j, Measurable (c i j)) ∧
      ∀ i j, ∀ x ∈ B i, ∀ y ∈ B i, (x,y) ∈ R i j → c i j x ≠ c i j y

/-- Record a countable family of independent Borel sets covering the
discarded points at each index. Empty families are permitted. -/
private def Admissible (R : ℕ → ℕ → Set (X × X)) (B : ℕ → ℕ → Set X) : Prop :=
  (∀ i j, MeasurableSet (B i j)) ∧ (∀ i, Monotone (B i)) ∧
    ∀ i j, ∃ D : Set (Set X), D.Countable ∧
      (∀ S ∈ D, MeasurableSet S ∧ RelIndependent (R i j) S) ∧
      ∀ x ∉ B i j, ∃ S ∈ D, x ∈ S

variable {R : ℕ → ℕ → Set (X × X)}

private theorem admissible_inter {I : Type} [Countable I] (B : I → ℕ → ℕ → Set X)
    (h : ∀ a, Admissible R (B a)) :
    Admissible R (fun i j => ⋂ a, B a i j) := by
  classical
  refine ⟨fun i j => MeasurableSet.iInter fun a => (h a).1 i j,
    fun i _ _ le => iInter_mono fun a => (h a).2.1 i le, ?_⟩
  intro i j
  choose D count good cover using fun a => (h a).2.2 i j
  refine ⟨⋃ a, D a, countable_iUnion count, ?_, ?_⟩
  · intro S hS
    obtain ⟨a, ha⟩ := mem_iUnion.mp hS
    exact good a S ha
  · intro x hx
    obtain ⟨a, ha⟩ := not_forall.mp (fun hh => hx (mem_iInter.mpr hh))
    obtain ⟨S, hS, hs⟩ := cover a x ha
    exact ⟨S, mem_iUnion.mpr ⟨a, hS⟩, hs⟩

private theorem admissible_cut (inc : ∀ i, Monotone (R i))
    {B : ℕ → ℕ → Set X} (h : Admissible R B) {i j : ℕ} {S : Set X}
    (ms : MeasurableSet S) (hs : RelIndependent (R i j) S) :
    Admissible R (fun r t => if r = i ∧ t ≤ j then B r t \ S else B r t) := by
  dsimp only [Admissible]
  refine ⟨?_, ?_, ?_⟩
  · intro r t
    split
    · exact (h.1 r t).inter ms.compl
    · exact h.1 r t
  · intro r t v le x hx
    dsimp only at hx ⊢
    by_cases hv : r = i ∧ v ≤ j
    · rw [ite_eq_left (show r = i ∧ t ≤ j from ⟨hv.1, le.trans hv.2⟩)] at hx
      rw [ite_eq_left hv]
      exact ⟨h.2.1 r le hx.1, hx.2⟩
    · rw [ite_eq_right hv]
      apply h.2.1 r le
      split at hx
      · exact hx.1
      · exact hx
  · intro r t
    by_cases ht : r = i ∧ t ≤ j
    · rw [ite_eq_left ht]
      obtain ⟨rfl, le⟩ := ht
      obtain ⟨D, count, good, cover⟩ := h.2.2 r t
      refine ⟨insert S D, count.insert _, ?_, ?_⟩
      · intro U hU
        rcases mem_insert_iff.mp hU with rfl | hu
        · exact ⟨ms, fun x hx y hy edge => hs x hx y hy (inc r le edge)⟩
        · exact good _ hu
      · intro x hx
        by_cases hS : x ∈ S
        · exact ⟨S, mem_insert _ _, hS⟩
        obtain ⟨U, hU, hu⟩ := cover x (fun hB => hx ⟨hB, hS⟩)
        exact ⟨U, mem_insert_of_mem _ hU, hu⟩
    · rw [ite_eq_right ht]
      exact h.2.2 r t

/-- Least cover indices give total Borel colorings on each complement.
If every point were discarded by an entire row, these rows would give
an indexed coloring of the whole space. -/
private theorem admissible_point (nc : ¬ IndexColor R)
    {B : ℕ → ℕ → Set X} (h : Admissible R B) : ∃ x, ∀ i, ∃ j, x ∈ B i j := by
  classical
  by_contra! no
  apply nc
  have color (i j : ℕ) : ∃ c : X → ℕ, Measurable c ∧
      ∀ x ∉ B i j, ∀ y ∉ B i j, (x,y) ∈ R i j → c x ≠ c y := by
    obtain ⟨D, count, good, cover⟩ := h.2.2 i j
    obtain ⟨V, eq⟩ := (count.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
    have ok (n : ℕ) : MeasurableSet (V n) ∧ RelIndependent (R i j) (V n) := by
      have hv : V n ∈ insert ∅ D := eq.symm ▸ mem_range_self n
      rcases mem_insert_iff.mp hv with empty | hu
      · rw [empty]
        exact ⟨MeasurableSet.empty, by simp [RelIndependent]⟩
      · exact good _ hu
    have ex (x : X) : ∃ n, x ∈ B i j ∨ x ∈ V n := by
      by_cases hx : x ∈ B i j
      · exact ⟨0, Or.inl hx⟩
      obtain ⟨U, hU, hu⟩ := cover x hx
      have mem : U ∈ range V := eq ▸ (show U ∈ insert ∅ D from mem_insert_of_mem _ hU)
      obtain ⟨n, rfl⟩ := mem
      exact ⟨n, Or.inr hu⟩
    refine ⟨fun x => Nat.find (ex x), measurable_find ex (fun n => (h.1 i j).union (ok n).1), ?_⟩
    intro x hx y hy edge same
    have vx := (Nat.find_spec (ex x)).resolve_left hx
    have vy := (Nat.find_spec (ex y)).resolve_left hy
    change Nat.find (ex x) = Nat.find (ex y) at same
    rw [same] at vx
    exact (ok _).2 x vx y vy edge
  choose c mc hc using color
  refine ⟨fun i => (⋃ j, B i j)ᶜ, c, fun i => (MeasurableSet.iUnion (h.1 i)).compl, ?_, mc, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := no x
    exact ⟨i, fun hx => (not_exists.mpr hi) (mem_iUnion.mp hx)⟩
  · intro i j x hx y hy
    exact hc i j x (fun h => hx (mem_iUnion.mpr ⟨j, h⟩))
      y (fun h => hy (mem_iUnion.mpr ⟨j, h⟩))

/-- Intersect one witness for each possible failure. Hence every test
surviving this intersection holds for every admissible array. -/
theorem index_prune [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (R : ℕ → ℕ → Set (X × X)) (ana : ∀ i j, AnalyticSet (R i j))
    (inc : ∀ i, Monotone (R i)) (nc : ¬ IndexColor R)
    {A : Type} [Countable A] (L : A → (ℕ → ℕ → Set X) → Prop)
    (mono : ∀ a B C, B ≤ C → L a B → L a C) :
    ∃ B : ℕ → ℕ → Set X, (∀ i j, MeasurableSet (B i j)) ∧ (∀ i, Monotone (B i)) ∧
      (∃ x, ∀ i, ∃ j, x ∈ B i j) ∧
      (∀ a, L a B → ∀ i (S : Set X), AnalyticSet S → ∀ j, RelIndependent (R i j) S →
        L a (fun r t => if r = i ∧ t ≤ j then B r t \ S else B r t)) ∧
      (∀ a, L a B → ∀ i (S : Set X), AnalyticSet S → (∀ j, RelIndependent (R i j) S) →
        L a (fun r t => if r = i then B r t \ S else B r t)) := by
  classical
  let I := {a : A // ∃ B, Admissible R B ∧ ¬ L a B}
  choose C adm bad using fun a : I => a.property
  let B (i j : ℕ) := ⋂ a, C a i j
  have hB : Admissible R B := admissible_inter C adm
  have live (a : A) (ha : L a B) (Y) (hY : Admissible R Y) : L a Y := by
    by_contra hn
    let b : I := ⟨a, Y, hY, hn⟩
    exact bad b (mono a B (C b) (fun i j => iInter_subset _ b) ha)
  have cut (i : ℕ) (S : Set X) (hs : AnalyticSet S) (j : ℕ) (ind : RelIndependent (R i j) S) :
      ∃ D, Admissible R D ∧ D ≤ (fun r t => if r = i ∧ t ≤ j then B r t \ S else B r t) := by
    -- Only the independent hull uses the symmetric closure.
    let U := R i j ∪ Prod.swap ⁻¹' R i j
    have au : AnalyticSet U := by
      rw [show U = _ from Set.union_eq_iUnion]
      apply AnalyticSet.iUnion
      intro z
      cases z
      · exact (ana i j).preimage continuous_swap
      · exact ana i j
    have su : ∀ x y, (x,y) ∈ U → (y,x) ∈ U :=
      fun _ _ h => h.elim Or.inr Or.inl
    have iu : RelIndependent U S :=
      fun x hx y hy h => h.elim (ind x hx y hy) (ind y hy x hx)
    obtain ⟨H, sub, mh, keep⟩ := exists_measurable_independent_hull
      MeasurableSet.univ.analyticSet hs au su iu
    have ih : RelIndependent (R i j) H :=
      fun x hx y hy h => keep x hx y hy (Or.inl h)
    refine ⟨_, admissible_cut inc hB mh ih, fun r t => ?_⟩
    dsimp only
    split
    · exact fun _ h => ⟨h.1, fun hx => h.2 (sub hx)⟩
    · exact le_rfl
  refine ⟨B, hB.1, hB.2.1, admissible_point nc hB, ?_, ?_⟩
  · intro a ha i S hs j ind
    obtain ⟨D, hD, le⟩ := cut i S hs j ind
    exact mono a D _ le (live a ha D hD)
  · intro a ha i S hs ind
    choose D hD le using fun j => cut i S hs j (ind j)
    refine mono a _ _ ?_ (live a ha _ (admissible_inter D hD))
    intro r t x hx
    have h := le t r t (mem_iInter.mp hx t)
    simpa only [le_refl, and_true] using h

end InvariantsUniversality.ProductsAndOrbit931
