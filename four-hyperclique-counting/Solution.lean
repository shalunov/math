module
public import UniformHyperclique

@[expose] public section

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 2000000
set_option maxRecDepth 1500

namespace FourHyperclique
open HCU HC4 HCU.Run HCU.Machine

open HCU.Plain

/-- One fixed machine, for every positive size. First the strictly increasing
ordinary count, then a partite count, then polynomially bounded natural weights.
The last clause covers the explicit address and arithmetic envelopes. -/
theorem counting : ∃ M : Design,
  (∀ start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (M.boot 0 n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ G : Hypergraph n,
        (M.ordinaryCost start G:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (M.ordinary G).val = (Finset.univ.filter (clique G)).card) ∧
  (∀ start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (M.boot 0 n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data 0 n,
        (M.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (M.run v).val = (Finset.univ.filter (found v)).card) ∧
  (∀ p start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (M.boot p n).val.w ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n,
        (M.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
        (M.run v).val =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (interpret v (0,i,j,k) * interpret v (1,i,j,l)) *
            (interpret v (2,i,k,l) * interpret v (3,j,k,l))) ∧
  (∀ p start : ℕ,
    ∃ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Safe M.N M.H M.W M.b M.U M.r M.rank p M.D (M.fixed p) n (M.width p n) ∧
      M.width p n ≤ c*(Nat.log 2 n+1) ∧
      ∀ v : Data p n, (M.fullCost start v:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ)) := by
  have ho := Plain.deterministic
  have hp := HCU.deterministic_hyperclique
  have hw := HCU.deterministic_count
  have hs := selected.fullResources
  unfold Plain.cost Plain.algorithm at ho
  generalize selected = m at ho hp hw hs
  refine ⟨⟨m.N,m.H,m.W,m.b,m.r,m.U,m.rank,m.D,
    Uniformity.radix_gt m.E,m.L,m.c⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [Design.ordinary, Design.ordinaryCost]
    exact ho
  · exact hp
  · exact hw
  · exact hs

open HC
/-- The separate arithmetic circuit statement permits constants from the base
field and any target commutative algebra; it makes no uniform running-time claim. -/
theorem circuit (K : Type) [Field K] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ p : Circuit (K ⊕ Fin 4 × Fin n × Fin n × Fin n),
      (p.gates:ℝ) ≤ C * (n:ℝ)^(3.731:ℝ) ∧
      ∀ (R : Type) [CommRing R] (a : K →+* R) (v : Fin 4 × Fin n × Fin n × Fin n → R),
        p.eval (Sum.elim a v) =
          ∑ i, ∑ j, ∑ k, ∑ l, (v (0,i,j,k) * v (1,i,j,l)) * (v (2,i,k,l) * v (3,j,k,l)) := by
  exact HC4.weighted_tetrahedra K

end FourHyperclique
