import IU1077CyclicAxis
import IU1077FirstFilling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

variable {L : Stage}

/-- At every attained stage the actual elementary images of seed
subgroups are precisely the cyclic ones, including the trivial image. -/
theorem cyclic_iff (r : Reached L) (H : Subgroup Seed) :
    elementary L H ↔ IsCyclic (H.map L.π) := by
  constructor
  · rintro ⟨g,hg⟩
    by_cases hf : Finite (H.map L.π)
    · rcases r.ready.finite_control _ hf with h|h
      · have := (Nat.card_eq_one_iff_unique.mp h).1
        exact ⟨1,fun x => ⟨0,Subsingleton.elim _ _⟩⟩
      have : Fact (Nat.card (H.map L.π)).Prime := ⟨h⟩
      exact isCyclic_of_prime_card rfl
    have : Infinite (H.map L.π) := ⟨hf⟩
    exact elementary_cyclic r.ready _ g
  intro h
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  exact ⟨g,by rw [hg]; infer_instance⟩

/-- A failed forcing request thus has a genuinely infinite noncyclic
proper image at a finite presentation relative to the seed. -/
theorem forcing_domain (r : Reached L) {n : ℕ} {H : Subgroup Seed}
    (hs : ForceStop L n H) :
    Listed L ∧ H.FG ∧ Infinite (H.map L.π) ∧ ¬ IsCyclic (H.map L.π) ∧ H.map L.π ≠ ⊤ := by
  refine ⟨r.listed,hs.1,⟨?_⟩,mt (cyclic_iff r H).mpr hs.2.1,hs.2.2.1⟩
  intro hf
  exact hs.2.1 ⟨1,inferInstance⟩

end
end IU1077.Cap.Filling
