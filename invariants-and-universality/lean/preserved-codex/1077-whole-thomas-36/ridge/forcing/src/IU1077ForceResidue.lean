import IU1077PrimitiveCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

/- For every residue class choose a primitive word first,
and only then choose a sufficiently large prime. -/
include h in
theorem fillings_in_cosets {K : Subgroup L.Q}
    (inf : Infinite K) (nc : ¬ IsCyclic K) (x : L.Q) (R m : ℕ) :
    ∃ N : ℕ, ∀ i < m, ∃ v ∈ K, Unrooted (v*x^i) ∧
      ∀ p : ℕ, N < p → Nat.Prime p → Odd p →
        let M := L.add {(v*x^i)^p}
        Eligible M ∧ keeps L M (seedWords.ball R) := by
  have ex (i : ℕ) : ∃ N : ℕ, ∃ v ∈ K, Unrooted (v*x^i) ∧
      ∀ p : ℕ, N < p → Nat.Prime p → Odd p →
        let M := L.add {(v*x^i)^p}
        Eligible M ∧ keeps L M (seedWords.ball R) := by
    obtain ⟨v,hv,u,_⟩ := primitive_coset h inf nc (x^i) 0
    obtain ⟨z,hz⟩ := (show Surjective L.π from QuotientGroup.mk'_surjective _) (v*x^i)
    have g := u
    rw [← hz] at g
    obtain ⟨N,f⟩ := power_ready h g.1 g.2
    obtain ⟨B,k⟩ := protected_power h g.1 g.2 R
    refine ⟨N+B,v,hv,u,?_⟩
    intro p big hp odd
    have e : L.add {(v*x^i)^p} = L.odd z z p := by
      rw [Level.odd,Level.powerWords,ite_eq_right g.1,hz]
    rw [e]
    exact ⟨(f p (by omega) hp odd).1,k p (by omega)⟩
  choose n f using ex
  obtain ⟨N,b⟩ := ((Set.finite_Iio m).image n).exists_le
  refine ⟨N,fun i hi => ?_⟩
  obtain ⟨v,hv,u,g⟩ := f i
  exact ⟨v,hv,u,fun p l => g p (lt_of_le_of_lt (b _ (mem_image_of_mem _ hi)) l)⟩

end
end IU1077.Cap.Filling
