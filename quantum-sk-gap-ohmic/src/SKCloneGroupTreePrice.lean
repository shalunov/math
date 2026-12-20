module
public import SKCloneGroupTreeRegular

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {J V : Type} [Fintype J] [Fintype V]

/-- The true group vector competitor has the same finite-N arity
cost as Pass11's scalar tree. No scalar replacement of the coupled
terminal score F is made. -/
theorem clone_group_arity_price {F : (V→ℝ)→ℝ} {C : ℝ}
    (n l : ℕ) (hn : 0<n) (hF : cloneVecControlled C F)
    (U : ℕ→V→J→ℝ) (w r : ℕ→ℝ)
    (h₀ : ∀ j,0≤w j) (h₁ : ∀ j,w j≤1) (hW : ∀ j,w j≤w (j+1)) (hr : ∀ j,0≤r j) :
    ∃ m : ℕ,0<m ∧ ∃ c : LeafCode m,
      (∫ z,cloneGroupTreeNum (cloneWindLinear U) F c (0 : Fin n→V→ℝ) z
        ∂white ((Fin n×J)×Wind m l)) -
        costAvg l c (fun j=>Real.sqrt n*r j) ≤
      (n:ℝ)*(cloneGroupBackward F l U w 0-∑ j∈Finset.range l,w j*(r j)^2/2) +
        Real.sqrt n*(∑ j∈Finset.range l,levelFee (w j) (r j)) := by
  let N := Real.sqrt n
  let A := fun j=>treeArity (N*r j*w j)
  have hN : 1≤N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hA (j : ℕ) : 0<A j := arity_pos _
  have hZ (j : ℕ) (h : w j=0) : A j=1 := by simp [A,h,arity_zero]
  obtain ⟨m,hm,c,hc,ht⟩ := clone_group_regular_tree n l hF U w
    (fun j=>N*r j) A h₀ h₁ hW hA hZ le_rfl (h₀ 0)
  refine ⟨m,hm,c,?_⟩
  specialize ht 0
  simp only [logCap,if_true,Pi.zero_apply,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,Fintype.card_fin] at ht
  have hb := tree_budget (w:=w) (r:=r) hN l h₀ hr
  have hSq : N^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  rw [hSq] at hb
  change _ - costAvg l c (fun j=>N*r j) ≤
    _ + N * (∑ j∈Finset.range l,levelFee (w j) (r j))
  change (∑ j∈Finset.range l,Real.log (A j)/w j) -
      (∑ j∈Finset.range l,N*r j*drawMean (A j)) ≤
        -(n:ℝ)*(∑ j∈Finset.range l,w j*(r j)^2/2)+
          N*(∑ j∈Finset.range l,levelFee (w j) (r j)) at hb
  linarith only [ht,hc,hb]

end SK
end
end
#print axioms SK.clone_group_arity_price
