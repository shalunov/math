import IU1853DenseMatrixTrees
import IU1853MatrixThinning

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- A failure of the specific one-step statement in Lemma 6.1. -/
def FrontFailure : Prop :=
  ∃ (n : ℕ) (T : Tree) (c : Set BinNode → Bool),
    ¬ ∃ W, Refines n W T ∧ ∃ b : Bool,
      ∀ V, Refines n V W → c (approx (n+1) V) = b

/-- The obstruction in the contradiction argument of Theorem 3.2.
Even a single matrix dominating the next selected level in every
one of the indicated cones is excluded, at every later height. -/
def MatrixFailure : Prop :=
  ∃ (n : ℕ) (c : (Front n → BinNode) → Bool) (l : ℕ → ℕ), StrictMono l ∧
    ∀ (j : ℕ) (r : Front n → BinNode), (∀ i,(r i).length = l j) →
      ∀ b : Bool, ¬ DenseLevelMatrix c r (l (j+1)) b

/-- Any failure at an arbitrary finite stem gives a failure of the
somewhere-dense level matrix assertion on thinned levels. -/
theorem matrix_failure_of_front_failure (h : FrontFailure) : MatrixFailure := by
  obtain ⟨n,T,c,hbad⟩ := h
  let f (w : Front n → BinNode) := c (nextApprox T w)
  refine ⟨n,f,matrix_thinning f ?_⟩
  rintro ⟨m,r,hr,b,hb⟩
  obtain ⟨D,hd,hprod⟩ := trees_from_dense_matrices f r hr b hb
  exact hbad ⟨graft T hd,graft_refines T hd,b,
    (one_step_iff_level_product T hd {a | c a = b}).2 hprod⟩

#print axioms matrix_failure_of_front_failure

end InvariantsUniversality.Return.CountableSeparation.Milliken
