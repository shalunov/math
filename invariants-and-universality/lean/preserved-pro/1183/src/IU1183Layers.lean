module
public import IU1183Nested
@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
universe u
variable {Y : Type u} [TopologicalSpace Y]

theorem before (P : ℕ → Set Y) (nest : ∀ n, closure (P (n+1)) ⊆ P n)
    (k : ℕ) (z : Y) (hz : z ∈ P k) : ∀ n, n < k → z ∈ P (n+1) := by
  have dec : Antitone P := antitone_nat_of_succ_le (fun i => subset_closure.trans (nest i))
  exact fun n hn => dec (Nat.succ_le_of_lt hn) hz

/-- Outside the intersection, only two consecutive cutoffs can vary
throughout a suitable neighborhood. The initial layer also covers
points outside the original open set. -/
theorem layers (P : ℕ → Set Y) (op : ∀ n, IsOpen (P n))
    (nest : ∀ n, closure (P (n+1)) ⊆ P n) (y : Y) :
    (∀ n, y ∈ P n) ∨ ∃ (k : ℕ) (V : Set Y), V ∈ 𝓝 y ∧ ∀ z ∈ V,
      (∀ n, n < k → z ∈ P (n+1)) ∧ ∀ n, k+2 ≤ n → z ∉ P n := by
  classical
  have dec : Antitone P := antitone_nat_of_succ_le (fun i => subset_closure.trans (nest i))
  by_cases h : ∃ n : ℕ, y ∉ P (n+1)
  · let k := Nat.find h
    have hy : y ∉ P (k+1) := Nat.find_spec h
    have early : ∀ᶠ z in 𝓝 y, ∀ n, n < k → z ∈ P (n+1) := by
      by_cases hk : k = 0
      · exact Eventually.of_forall (fun _ _ hn => False.elim (by omega))
      have hp : y ∈ P k := by
        have he : y ∈ P (k-1+1) := not_not.mp (Nat.find_min h (show k-1 < k by omega))
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
      filter_upwards [(op k).mem_nhds hp] with z hz
      exact before P nest k z hz
    have late : (closure (P (k+2)))ᶜ ∈ 𝓝 y :=
      isClosed_closure.isOpen_compl.mem_nhds (fun ht => hy (nest (k+1) ht))
    refine Or.inr ⟨k,_,inter_mem early late,fun z hz => ⟨hz.1,?_⟩⟩
    exact fun _ hn hm => hz.2 (subset_closure (dec hn hm))
  exact Or.inl (fun n => dec (Nat.le_succ n) (not_not.mp (fun hn => h ⟨n,hn⟩)))

#check before
#check layers
#print axioms before
#print axioms layers
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
end
