import IU931PairMeagre

/-! Coding a binary choice on each successive finite block of the grid. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set CubeTrace

/-- A bit outside all blocks is fixed at false. For differences below row i,
only blocks assigned to an input row strictly below i can contribute. -/
theorem miller_blocks (k : ℕ → ℕ) (hk : ∀ i, {n | k n = i}.Infinite)
    (S : ℕ → Set (ℕ × ℕ)) (fin : ∀ n, (S n).Finite) (mono : Monotone S)
    (t : ℕ → Bool → Grid)
    (same : ∀ n a b, a < k n → t n false a b = t n true a b) :
    ∃ P : Grid → Grid, Continuous P ∧ (∀ c d, E3 c d → E3 (P c) (P d)) ∧
      (∀ c d i, (∀ j < i, {n | k n = j ∧ readRows k c n ≠ readRows k d n}.Finite) →
        {e : ℕ × ℕ | e.1 < i ∧ P c e.1 e.2 ≠ P d e.1 e.2}.Finite) ∧
      (∀ (c : Grid) n a b, (a,b) ∈ S (n+1) \ S n → P c a b = t n (readRows k c n) a b) := by
  classical
  let used (a b : ℕ) := ∃ n, (a,b) ∈ S (n+1) \ S n
  let P (c : Grid) (a b : ℕ) :=
    if h : used a b then t h.choose (readRows k c h.choose) a b else false
  have block (c : Grid) (n a b : ℕ) (h : (a,b) ∈ S (n+1) \ S n) :
      P c a b = t n (readRows k c n) a b := by
    have hu : used a b := ⟨n, h⟩
    have eq : hu.choose = n := by
      rcases lt_trichotomy hu.choose n with lt | eq | gt
      · exact (h.2 (mono (Nat.succ_le_of_lt lt) hu.choose_spec.1)).elim
      · exact eq
      · exact (hu.choose_spec.2 (mono (Nat.succ_le_of_lt gt) h.1)).elim
    simp only [P, dite_eq_left hu, eq]
  have cont : Continuous P := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    by_cases hu : used a b
    · simp only [P, dite_eq_left hu]
      exact (continuous_of_discreteTopology (f := fun bit => t hu.choose bit a b)).comp
        ((continuous_apply hu.choose).comp (continuous_readRows k))
    · simp only [P, dite_eq_right hu]
      exact continuous_const
  have bound (c d : Grid) (i : ℕ)
      (hf : ∀ j < i, {n | k n = j ∧ readRows k c n ≠ readRows k d n}.Finite) :
      {e : ℕ × ℕ | e.1 < i ∧ P c e.1 e.2 ≠ P d e.1 e.2}.Finite := by
    let D (j : ℕ) := {n | k n = j ∧ readRows k c n ≠ readRows k d n}
    have stages : (⋃ j ∈ {j | j < i}, D j).Finite :=
      (finite_lt_nat i).biUnion fun j hj => hf j hj
    apply (stages.biUnion (t := fun n => S (n+1)) fun n _ => fin (n+1)).subset
    rintro ⟨a, b⟩ ⟨ha, ne⟩
    change a < i at ha
    change P c a b ≠ P d a b at ne
    have hu : used a b := by
      by_contra hn
      exact ne (by simp only [P, dite_eq_right hn])
    obtain ⟨n, hn⟩ := hu
    rw [block c n a b hn, block d n a b hn] at ne
    have diff : readRows k c n ≠ readRows k d n :=
      fun eq => ne (congrArg (fun bit => t n bit a b) eq)
    have le : k n ≤ a := by
      by_contra! h
      apply ne
      cases readRows k c n <;> cases readRows k d n <;> simp [same n a b h]
    exact mem_iUnion₂.mpr ⟨n, mem_iUnion₂.mpr ⟨k n, le.trans_lt ha, rfl, diff⟩, hn.1⟩
  refine ⟨P, cont, ?_, bound, block⟩
  intro c d h a
  have row := bound c d (a+1) fun j _ => (readRows_iff hk c d).mp h j
  exact (row.image Prod.snd).subset fun b hb => ⟨(a,b), ⟨Nat.lt_succ_self a, hb⟩, rfl⟩

end InvariantsUniversality.ProductsAndOrbit931
