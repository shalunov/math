import IU1853LevelMatrix

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- A failed density requirement persists at every later level.
The finitely many root tuples at a fixed level, with their two
colours, therefore admit a common strictly later failure level. -/
theorem matrix_common_failure {n : ℕ} (c : (Front n → BinNode) → Bool)
    (h : ¬ ∃ (m : ℕ) (r : Front n → BinNode), (∀ i,(r i).length = m) ∧
      ∃ b : Bool, ∀ k, m ≤ k → DenseLevelMatrix c r k b) (m : ℕ) :
    ∃ K : ℕ, m < K ∧ ∀ r : Front n → BinNode, (∀ i,(r i).length = m) →
      ∀ b : Bool, ¬ DenseLevelMatrix c r K b := by
  classical
  let Q := (Front n → Front m) × Bool
  have failure (q : Q) :
      ∃ k : ℕ, m ≤ k ∧ ¬ DenseLevelMatrix c (fun i => (q.1 i).val) k q.2 := by
    by_contra hn
    apply h
    refine ⟨m,fun i => (q.1 i).val,fun i => (q.1 i).property,q.2,?_⟩
    exact fun k hk => not_not.1 (fun hd => hn ⟨k,hk,hd⟩)
  choose k _ hf using failure
  obtain ⟨M,hM⟩ := (finite_range k).bddAbove
  refine ⟨max (m+1) M,(Nat.lt_succ_self m).trans_le (le_max_left _ _),?_⟩
  intro r hr b hd
  let q : Q := ⟨fun i => ⟨r i,hr i⟩,b⟩
  have hk : k q ≤ M := hM (mem_range_self q)
  exact hf q (hd.mono (hk.trans (le_max_right _ _)))

/-- Thinning in the contradiction argument of Theorem 3.2. Each
successive chosen level excludes every monochromatic matrix dense
at that level in any tuple of cones from the preceding level. -/
theorem matrix_thinning {n : ℕ} (c : (Front n → BinNode) → Bool)
    (h : ¬ ∃ (m : ℕ) (r : Front n → BinNode), (∀ i,(r i).length = m) ∧
      ∃ b : Bool, ∀ k, m ≤ k → DenseLevelMatrix c r k b) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ j : ℕ, ∀ r : Front n → BinNode,
      (∀ i,(r i).length = l j) → ∀ b : Bool, ¬ DenseLevelMatrix c r (l (j+1)) b := by
  choose nextLevel hlt hfail using matrix_common_failure c h
  let l : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ m => nextLevel m)
  exact ⟨l,strictMono_nat_of_lt_succ (fun j => hlt (l j)),fun j => hfail (l j)⟩

#print axioms matrix_common_failure
#print axioms matrix_thinning

end InvariantsUniversality.Return.CountableSeparation.Milliken
