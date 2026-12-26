import MBV.TailUpper
import MBV.TailCard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ ρ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}

/-- Apply the product diagonal to the actual graph names in a receiving tuple.
The embedding and both adjacency comparisons are read on the same condition. -/
theorem Diagonal.no_tuple {P J : Type u} [Preorder P] {c : PosetRO P}
    (diag : Diagonal A S P ρ) (hJ : #J ≤ ρ) (hc : c ≠ ⊥) :
    ¬ TupleCover P J (fun i : {i // i ∈ S ∧ succ (A.ν i) < ρ} => succ (A.ν i.val)) c := by
  rintro ⟨D,hD,cov⟩
  let T := {i // i ∈ S ∧ succ (A.ν i) < ρ}
  let b (i : T) := succ (A.ν i.val)
  let L (i : T) := ordLabel (b i).ord
  choose H he using fun (j : J) (i : T) => receiver_matrix (ρ := b i) (D j i)
  obtain ⟨G,miss⟩ := diag J hJ H
  have hp : ∃ p : P, condition p ≤ c := by
    by_contra hn
    exact hc (bot_unique (fun p hp => (hn ⟨p,(condition_le_iff _ _).2 hp⟩).elim))
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,_,j,g,hg⟩ := cov ⊤ (fun i => (G i).readGraph (L i))
    (fun i => graph_actual (ordLabel_inj _) _) p hp le_top
  obtain ⟨i,hi⟩ := miss j
  have hx (x y : DeltaCount.Stage (b i)) : condition q ⊓ (G i).bit x y =
      condition q ⊓ mem (pair (check (L i x)) (check (L i y))) ((G i).readGraph (L i)) := by
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read (L i) (ordLabel_inj _)]
  have hy (x y : DeltaCount.Stage (b i)) : condition q ⊓ (H j i).bit x y =
      condition q ⊓ mem (pair (check (L i x)) (check (L i y))) (D j i) := by
    simpa only [top_inf_eq] using congrArg (condition q ⊓ ·) (he j i ⊤ (hD j i) x y)
  obtain ⟨f,hf⟩ := map_of_embedding (ordLabel_inj _) hx hy (hg i)
  exact hi q f hf

#print axioms Diagonal.no_tuple
end MixedBV
end
