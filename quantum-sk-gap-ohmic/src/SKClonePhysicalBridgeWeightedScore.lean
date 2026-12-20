module
public import SKClonePhysicalBridgePathCoordinates
public import SKClonePhysicalBridgeBackwardFloor

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

def cloneBridgeNodeWeight (n : ℕ) (a : ℕ→ℝ) (i : Fin (n+1)) : ℝ :=
  if i.val < n then a (i.val+1)-a i.val else 1-a n

theorem clone_bridge_node_weight_nonneg {n : ℕ} {a : ℕ→ℝ} (ha : Monotone a)
    (ha₁ : a n≤1) (i : Fin (n+1)) : 0≤cloneBridgeNodeWeight n a i := by
  unfold cloneBridgeNodeWeight
  split
  · exact sub_nonneg.mpr (ha (Nat.le_succ _))
  · exact sub_nonneg.mpr ha₁

theorem clone_bridge_node_weight_total (n : ℕ) (a : ℕ→ℝ) :
    (∑ i : Fin (n+1),cloneBridgeNodeWeight n a i)=1-a 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [cloneBridgeNodeWeight,Fin.val_castSucc,Fin.is_lt,if_true,Fin.val_last,lt_self_iff_false,if_false]
  rw [Fin.sum_univ_eq_sum_range (fun i=>a (i+1)-a i),Finset.sum_range_sub]
  ring

def cloneBridgeWeightedPosition (n : ℕ) (a : ℕ→ℝ) (r x : ℝ) (p : Fin (n+1)→ℝ) : ℝ :=
  ∑ i : Fin (n+1),cloneBridgeNodeWeight n a i*cloneBridgePosition r x p (i.val+1)

def cloneBridgePrefixCoefficient (n : ℕ) (a : ℕ→ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ i : Fin (n+1),if j.val ≤ i.val then cloneBridgeNodeWeight n a i else 0

theorem clone_bridge_prefix_coefficient_bounds {n : ℕ} {a : ℕ→ℝ} (ha : Monotone a)
    (_ha₀ : 0≤a 0) (ha₁ : a n≤1) (j : Fin (n+1)) :
    0≤cloneBridgePrefixCoefficient n a j ∧ cloneBridgePrefixCoefficient n a j≤1-a 0 := by
  unfold cloneBridgePrefixCoefficient
  refine ⟨sum_nonneg (fun i _=>by split; exact clone_bridge_node_weight_nonneg ha ha₁ i; positivity),?_⟩
  rw [← clone_bridge_node_weight_total n a]
  exact sum_le_sum fun i _=>by split; exact le_rfl; exact clone_bridge_node_weight_nonneg ha ha₁ i

theorem clone_bridge_weighted_position_linear_coordinates (n : ℕ) (a : ℕ→ℝ) (r x : ℝ)
    (p : Fin (n+1)→ℝ) :
    cloneBridgeWeightedPosition n a r x p=
      (1-a 0)*x+r*(∑ j : Fin (n+1),cloneBridgePrefixCoefficient n a j*p j) := by
  unfold cloneBridgeWeightedPosition cloneBridgePosition cloneBridgePrefixCoefficient
  simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,
    mul_left_comm _ r,← Finset.mul_sum,Finset.sum_mul]
  rw [← Finset.sum_mul,clone_bridge_node_weight_total]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _=>?_ 
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases e : i.val≤j.val
  · simp only [if_pos e,if_pos (Nat.lt_succ_of_le e)]
  · simp only [if_neg e,if_neg (fun h=>e (Nat.le_of_lt_succ h)),mul_zero,zero_mul]

set_option maxHeartbeats 1400000 in
/-- The exact path density, after removing its own terminal partition,
is bounded by a constant times one weighted absolute Gaussian score.
All terminal and intermediate weights are the original left-mass
increments, not arbitrary chosen observation times. -/
theorem clone_bridge_original_score_envelope {F : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) (a : ℕ→ℝ) (ha : Monotone a)
    (ha₀ : 0≤a 0) (ha₁ : a n≤1)
    (r L x : ℝ) (h : ∀ y,|y|-L≤F y) (p : Fin (n+1)→ℝ) :
    Real.exp (cloneBridgeRawExponent F r (n+1) a x p)/Real.exp (F (cloneBridgePosition r x p (n+1))) ≤
      Real.exp (L-|cloneBridgeWeightedPosition n a r x p|) := by
  let X := fun i=>cloneBridgePosition r x p i
  let G := fun i=>suffix F a r (n+1) i (X i)
  have g (i : ℕ) : |X i|-L≤G i :=
    clone_bridge_every_suffix_absolute_floor hF a (fun j=>ha₀.trans (ha (Nat.zero_le j))) r L h (n+1) i (X i)
  have g0 : -L≤G 0 := by
    simpa only [zero_sub] using (sub_le_sub_right (abs_nonneg _) L).trans (g 0)
  have gSum : (∑ i : Fin (n+1),cloneBridgeNodeWeight n a i*(|X (i.val+1)|-L))≤
      ∑ i : Fin (n+1),cloneBridgeNodeWeight n a i*G (i.val+1) :=
    sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (g (i.val+1)) (clone_bridge_node_weight_nonneg ha ha₁ i)
  have hAbs : |cloneBridgeWeightedPosition n a r x p|≤
      ∑ i : Fin (n+1),cloneBridgeNodeWeight n a i*|X (i.val+1)| := by
    unfold cloneBridgeWeightedPosition
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    exact sum_congr rfl fun i _=>by rw [abs_mul,abs_of_nonneg (clone_bridge_node_weight_nonneg ha ha₁ i)]
  have hG : (∑ i : Fin (n+1),cloneBridgeNodeWeight n a i*G (i.val+1))=
      (∑ i∈range n,(a (i+1)-a i)*G (i+1))+(1-a n)*G (n+1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [cloneBridgeNodeWeight,Fin.val_castSucc,Fin.is_lt,if_true,Fin.val_last,lt_self_iff_false,if_false]
    rw [Fin.sum_univ_eq_sum_range (fun i=>(a (i+1)-a i)*G (i+1))]
  have hL : |cloneBridgeWeightedPosition n a r x p|-L≤
      a 0*G 0+(∑ i∈range n,(a (i+1)-a i)*G (i+1))+(1-a n)*G (n+1) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      clone_bridge_node_weight_total,hG] at gSum
    have e : -a 0*L≤a 0*G 0 := by
      simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_left g0 ha₀
    linarith only [hAbs,gSum,e]
  rw [clone_bridge_raw_normalizer_cancels,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -a 0*G 0+(-(1-a n)*G (n+1)-∑ i∈range n,(a (i+1)-a i)*G (i+1))≤_
  linarith only [hL]

end SK
end
end
#print axioms SK.clone_bridge_node_weight_nonneg
#print axioms SK.clone_bridge_node_weight_total
#print axioms SK.clone_bridge_prefix_coefficient_bounds
#print axioms SK.clone_bridge_weighted_position_linear_coordinates
#print axioms SK.clone_bridge_original_score_envelope
