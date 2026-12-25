import Solution.SolverCost

/-! Schedule for materializing the normalized halfspaces and reading out
the repaired coordinates. The projection loop itself is in SolverCost.
The tables are dense, with a membership bit per row and vertex. Coordinates
are indexed by their tag and tuple. Scales are interned by linear search.
All charges are padded upper counts in the rational-register model. -/
namespace Cube.Fit.Norm
open Finset Coin
variable {n m b : ℕ}

/-- For n vertices, m rows, lists of lengths u,j, s distinct scales,
d coordinates and r materialized facets, the schedule reserves

* 32 units per input cell, scale comparison and coordinate for setup,
* 32 per row descriptor or candidate in the three-index intersection scan,
* 64 per term per coefficient (including one slot for the right side).
  This includes the two keep comparisons and their products, a basis
  probe, the squared scale, both q factors and all three accumulators.
  Even a short row is charged a vertex scan and a full budget sweep.
* 32 per repaired entry for lookup, rescaling, subtraction, clipping and
  write, including a full scale lookup for each repaired singleton. -/
def schedule (n m u j s d r : ℕ) : ℕ :=
  32 * (1+n+m+n*m+m*m+d) +
  32 * (1+j*(2+u+j)+j^3*(u+1)) +
  r*(d+1)*(64*(1+n+s*(1+m*(1+m)))) +
  32*(1+n*m+n*s*(m+1))

def matrixMax (n m : ℕ) := schedule n m n m m (maxDim n m) (maxRows n m)

theorem matrixMax_mono {n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    matrixMax n m ≤ matrixMax n' m' := by
  unfold matrixMax schedule maxDim maxRows
  gcongr

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]

def matrixCost (vs : List V) (js : List I) (A : I → Finset V) (v t q : I → ℚ) :=
  schedule (Fintype.card V) (Fintype.card I) vs.length js.length
    (Fintype.card (S t)) (Fintype.card (X V t)) (facets vs js A v t q).length

theorem matrix_le (vs : List V) (js : List I) (A : I → Finset V) (v t q : I → ℚ)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hvs : vs.length ≤ n) (hjs : js.length ≤ m) :
    matrixCost vs js A v t q ≤ matrixMax n m := by
  have hs := (levelCount t).trans hm
  have hd : Fintype.card (X V t) ≤ maxDim n m := by
    apply (dim_bound V t).trans
    unfold maxDim
    gcongr
  have hr : (facets vs js A v t q).length ≤ maxRows n m := by
    apply (rows_bound vs js A v t q).trans
    unfold maxRows
    gcongr
  unfold matrixCost matrixMax schedule
  gcongr

theorem matrix_bit_le (vs : List V) (js : List I) (A : I → Finset V) (v t q : I → ℚ)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hvs : vs.length ≤ n) (hjs : js.length ≤ m) :
    matrixCost vs js A v t q * tariff (2*solverWidth b n m) ≤
    matrixMax n m * tariff (2*solverWidth b n m) :=
  Nat.mul_le_mul_right _ (matrix_le vs js A v t q hn hm hvs hjs)

variable {v t q : I → ℚ} {A : I → Finset V}

/-- Any partial budget sum is the full sum with some summands replaced
by zero. Allow an arbitrary mask, including non-contiguous prefixes. -/
theorem matrix_budget_prefix (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (ht : ∀ i, Coin.Small b (t i)) (hq : ∀ i, Coin.Small b (q i))
    (v : I → ℚ) (l : X V t) (mask : S t → I → I → Bool) :
    Coin.Small (solverWidth b n m) (∑ s : S t, ∑ j, ∑ k,
      if mask s j k then s.val^2 * q j * q k * C v (unitVec l) s j k else 0) := by
  have hc (s : S t) (j k : I) : Coin.Small 0 (C v (unitVec l) s j k) := by
    unfold C unitVec
    split_ifs <;> first | exact small0 | exact small1
  have elt (s : S t) (j k : I) : Coin.Small (4*b+4)
      (if mask s j k then s.val^2 * q j * q k * C v (unitVec l) s j k else 0) := by
    split
    · have hs : Coin.Small b s.val := by
        obtain ⟨i,_,e⟩ := mem_image.mp s.property
        rw [← e]; exact ht _
      rw [pow_two]
      exact ((((hs.mul hs).mul (hq j)).mul (hq k)).mul (hc s j k)).mono (by omega)
    · exact small0
  apply (Small.sum univ fun s => Small.sum univ fun j => Small.sum univ (elt s j)).mono
  simp only [card_univ]
  have h := (levelCount t).trans hm
  apply le_trans (b := m*(m*(m*(4*b+5)+1)+1))
  · gcongr
  unfold solverWidth coreWidth Descent.Bits.width W
  omega

/-- Partial ordinary row sums, including rows restricted by sample masks. -/
theorem matrix_row_prefix (hn : Fintype.card V ≤ n) (l : X V t)
    (j : I) (P : Finset V) :
    Coin.Small (solverWidth b n m) (∑ i ∈ P, Y A (unitVec l) j i) := by
  have h (i : V) : Coin.Small 0 (Y A (unitVec l) j i) := by
    unfold Y unitVec
    split_ifs <;> first | exact small0 | exact small1
  apply (Small.sum P h).mono
  have hp := (card_le_univ P).trans hn
  unfold solverWidth maxPrec
  omega

omit [DecidableEq V] [DecidableEq I] [Fintype I] in
/-- The magnitudes of the products used only to decide keep.
Coin.cross handles comparison scratch products at twice this width. -/
theorem matrix_keep (hn : Fintype.card V ≤ n) (hv : ∀ j, Coin.Small b (v j)) (j : I) :
    Coin.Small (solverWidth b n m) (1000*(Fintype.card V:ℚ)*v j) := by
  have h : Coin.Small 10 1000 := by unfold Coin.Small; decide
  exact ((h.mul (Small.nat _)).mul (hv j)).mono (by unfold solverWidth maxPrec;omega)

end Cube.Fit.Norm

