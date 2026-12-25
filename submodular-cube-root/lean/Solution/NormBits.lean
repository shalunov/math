import Solution.Normal

/-! A polynomial magnitude bound for all rational coefficients and right
sides of the normalized halfspaces. Coordinates are probed with unit vectors,
and the triple sum is charged with its full syntax even at zero entries. -/
open Finset
namespace Cube.Fit.Norm
open Cube.Fit.Coin
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]

def W (b n m : ℕ) := n + 2*b + 10 + m * (m * (m * (4*b+5) + 1) + 1)

private lemma neg_bits {a : ℕ} {x : ℚ} (h : Coin.Small a x) : Coin.Small a (-x) := by
  simpa [Coin.Small] using h

private lemma unit_bits {U : Type} [DecidableEq U] (x y : U) :
    Coin.Small 0 (unitVec x y) := by
  unfold unitVec
  split
  · exact small1
  · exact small0

variable [DecidableEq I] {v t q : I → ℚ} {b : ℕ} {A : I → Finset V}

omit [Fintype V] in
private lemma Y_bits (l : X V t) (j : I) (i : V) : Coin.Small 0 (Y A (unitVec l) j i) := by
  unfold Y
  split
  · exact unit_bits _ _
  · exact small0

private lemma C_bits (l : X V t) (s : S t) (j k : I) : Coin.Small 0 (C v (unitVec l) s j k) := by
  unfold C
  split
  · exact unit_bits _ _
  · exact small0

private lemma Y_sum_bits (l : X V t) (j : I) (B : Finset V) :
    Coin.Small (Fintype.card V) (∑ i ∈ B, Y A (unitVec l) j i) := by
  apply (Small.sum B (Y_bits (A:=A) l j)).mono
  simpa using card_le_univ B

private lemma budget_bits (ht : ∀ i, Coin.Small b (t i)) (hq : ∀ i, Coin.Small b (q i))
    (l : X V t) :
    Coin.Small (W b (Fintype.card V) (Fintype.card I)) ((budgetF V v t q).a l) := by
  let m := Fintype.card I
  have card : (univ : Finset (S t)).card ≤ m := by
    rw [card_univ,Fintype.card_coe]
    exact (card_image_le (s:=univ) (f:=t)).trans (card_univ.le)
  have elt (s : S t) (j k : I) :
      Coin.Small (4*b+4) (s.val^2 * q j * q k * C v (unitVec l) s j k) := by
    have hs : Coin.Small b s.val := by
      obtain ⟨i,_,e⟩ := mem_image.mp s.property
      rw [← e]
      exact ht _
    rw [pow_two]
    exact ((((hs.mul hs).mul (hq j)).mul (hq k)).mul
      (C_bits (v:=v) l s j k)).mono (by omega)
  apply (Small.sum univ fun s => Small.sum univ fun j => Small.sum univ (elt s j)).mono
  apply le_trans (Nat.mul_le_mul_right _ card)
  simp only [card_univ,m,W]
  exact Nat.le_add_left _ _

theorem facets_bits {vs : List V} {js : List I}
    (hv : ∀ i, Coin.Small b (v i)) (ht : ∀ i, Coin.Small b (t i)) (hq : ∀ i, Coin.Small b (q i)) :
    Descent.Bits.Input (W b (Fintype.card V) (Fintype.card I)) (facets vs js A v t q) := by
  intro r hr
  have seven : Coin.Small 3 (7:ℚ) := by unfold Coin.Small; decide
  simp only [facets,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hr
  rcases hr with rfl | h | h
  · exact ⟨small1,budget_bits ht hq⟩
  · obtain ⟨j,_,h⟩ := h
    rcases h with rfl | rfl | ⟨i,_,rfl⟩ | ⟨k,_,rfl⟩
    · refine ⟨(neg_bits (((hv j).div seven).div (ht j))).mono (by unfold W;omega),fun l => ?_⟩
      exact (neg_bits (Y_sum_bits (A:=A) l j univ)).mono (by unfold W;omega)
    · exact ⟨small1, fun l => (Y_sum_bits (A:=A) l j univ).mono (by unfold W;omega)⟩
    · refine ⟨small0, fun l => ?_⟩
      exact ((Y_bits (A:=A) l j i).sub (unit_bits l (.inl (atRow t j,i)))).mono
        (by unfold W;omega)
    · exact ⟨((hv k).div (ht j)).mono (by unfold W;omega),
        fun l => (Y_sum_bits (A:=A) l j (A k)).mono (by unfold W;omega)⟩
  · obtain ⟨j,_,k,_,u,_,i,_,rfl⟩ := h
    refine ⟨small0,fun l => ?_⟩
    exact ((unit_bits l (.inl (atRow t j,i))).sub (C_bits (v:=v) l (atRow t j) k u)).mono
      (by unfold W;omega)

end Cube.Fit.Norm

