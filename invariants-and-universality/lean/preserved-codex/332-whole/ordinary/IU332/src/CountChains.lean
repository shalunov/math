import CountDefs

/-! §3.3.2, L453–454. Disjoint countably infinite pools of actual Cantor
points, each split into infinite levels. Initial unions give strict chains. -/
namespace InvariantsUniversality.CountArity
open Set Function

/-- The unique true coordinate records the pool, level and position. -/
def poolPoint (n i j : ℕ) : Cantor := fun x => decide (x = Nat.pair n (Nat.pair i j))

theorem poolPoint_eq_iff {n i j m k l : ℕ} :
    poolPoint n i j = poolPoint m k l ↔ n = m ∧ i = k ∧ j = l := by
  constructor
  · intro h
    simpa [poolPoint] using congrFun h (Nat.pair n (Nat.pair i j))
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

def pool (n : ℕ) : Set Cantor := range fun p : ℕ × ℕ => poolPoint n p.1 p.2

theorem pool_countable (n : ℕ) : (pool n).Countable := countable_range _

theorem pool_disjoint {n m : ℕ} (h : n ≠ m) : Disjoint (pool n) (pool m) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩ ⟨⟨k,l⟩,e⟩
  exact h (poolPoint_eq_iff.mp e.symm).1

def chain (n k : ℕ) : Set Cantor := {x | ∃ i j, i ≤ k ∧ poolPoint n i j = x}

theorem chain_subset_pool (n k : ℕ) : chain n k ⊆ pool n := by
  rintro x ⟨i,j,_,e⟩
  exact ⟨(i,j),e⟩

theorem chain_infinite (n k : ℕ) : (chain n k).Infinite :=
  infinite_of_injective_forall_mem (f := poolPoint n k)
    (fun _ _ h => (poolPoint_eq_iff.mp h).2.2) fun j => ⟨k,j,le_rfl,rfl⟩

theorem pool_infinite (n : ℕ) : (pool n).Infinite :=
  (chain_infinite n 0).mono (chain_subset_pool n 0)

/-- Inclusion records both the pool and the order of levels, with no cross-pool edges. -/
theorem chain_subset_iff {n m k l : ℕ} : chain n k ⊆ chain m l ↔ n = m ∧ k ≤ l := by
  constructor
  · intro h
    obtain ⟨i,j,hi,e⟩ := h (show poolPoint n k 0 ∈ chain n k from ⟨k,0,le_rfl,rfl⟩)
    obtain ⟨hn,hk,_⟩ := poolPoint_eq_iff.mp e.symm
    exact ⟨hn,hk ▸ hi⟩
  · rintro ⟨rfl,h⟩ x ⟨i,j,hi,e⟩
    exact ⟨i,j,hi.trans h,e⟩

def model (r : Cantor) (i : Idx r) := chain i.1 i.2.val

theorem model_spec (r : Cantor) :
    Injective (model r) ∧ (∀ i, (model r i).Countable ∧ (model r i).Infinite) ∧
      ∀ i j, Comp (model r i) (model r j) ↔ i ≠ j ∧ i.1 = j.1 := by
  let a := model r
  have inj : Injective a := by
    rintro ⟨n,k⟩ ⟨m,l⟩ h
    change chain n k.val = chain m l.val at h
    obtain ⟨rfl,hk⟩ := chain_subset_iff.mp h.subset
    have hl := (chain_subset_iff.mp h.symm.subset).2
    exact congrArg (Sigma.mk n) (Fin.ext (le_antisymm hk hl))
  refine ⟨inj, fun i => ⟨(pool_countable i.1).mono (chain_subset_pool i.1 i.2.val),
    chain_infinite i.1 i.2.val⟩, ?_⟩
  intro i j
  constructor
  · rintro ⟨h, sub | sub⟩
    · exact ⟨fun e => h (congrArg a e), (chain_subset_iff.mp sub).1⟩
    · exact ⟨fun e => h (congrArg a e), (chain_subset_iff.mp sub).1.symm⟩
  · rintro ⟨h,he⟩
    refine ⟨fun e => h (inj e), ?_⟩
    rcases le_total i.2.val j.2.val with hij | hji
    · exact Or.inl (chain_subset_iff.mpr ⟨he,hij⟩)
    · exact Or.inr (chain_subset_iff.mpr ⟨he.symm,hji⟩)

theorem chains (r : Cantor) :
    ∃ a : Idx r → Set Cantor, Injective a ∧ (∀ i, (a i).Countable ∧ (a i).Infinite) ∧
      ∀ i j, Comp (a i) (a j) ↔ i ≠ j ∧ i.1 = j.1 :=
  ⟨model r,model_spec r⟩

end InvariantsUniversality.CountArity
