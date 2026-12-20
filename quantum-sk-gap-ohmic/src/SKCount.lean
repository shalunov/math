module
public import SKBranchCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
noncomputable def massRate (b : Bool) (q j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => branchRate b q (j+k) * massRate b q j k

theorem rate_nn (b : Bool) (q j k : ℕ) : 0 ≤ massRate b q j k := by
  induction k with
  | zero => rw [massRate];exact zero_le_one
  | succ k ih => rw [massRate];positivity

theorem rate_split (b : Bool) (q j a c : ℕ) :
    massRate b q j (a+c) = massRate b q (j+c) a * massRate b q j c := by
  induction a with
  | zero => rw [zero_add,massRate,one_mul]
  | succ a ih =>
    rw [Nat.succ_add,massRate,massRate,ih,show j+(a+c)=j+c+a by omega,mul_assoc]

theorem charged_history (hn : 0 < n) (b : Bool) (ht : T ⊆ S) (w : Word T)
    (qs : List (Pair n)) (j : ℕ) (h : rooted S qs) (hj : qs.length ≤ j) :
    positions (historiesOf w) (fun t => charge b S (t.edges++qs)) ≤
      massRate b S.card j w.order * charge b S qs := by
  induction w generalizing qs j with
  | base A _ => simp [historiesOf,positions,Word.order,massRate]
  | adj w ih =>
    rw [historiesOf,pos_map,Word.order]
    exact ih _ _ h hj
  | mul a c ia ic =>
    rw [historiesOf,pos_cross,pos_comm,Word.order,rate_split,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ic _ _ h hj) (rate_nn ..))
    rw [← pos_left]
    apply pos_le
    intro t m
    have v := verify_history c t m
    simp only [mergeTerms,List.append_assoc]
    exact ia (t.edges++qs) (j+c.order) (root_append (rooted_mono ht v.2.2.1) h)
      (by rw [List.length_append];have := v.1;omega)
  | ad a ia =>
    rw [historiesOf,pos_flat,Word.order,massRate,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ia _ _ h hj) (Nat.cast_nonneg _))
    rw [← pos_left]
    apply pos_le
    intro t m
    have v := verify_history a t m
    exact children_budget hn b t qs (root_append (rooted_mono ht v.2.2.1) h)
      (by rw [List.length_append];have := v.1;omega) ht

theorem rate_all (q k : ℕ) :
    massRate false q 0 k ≤ (2 * (((q:ℝ)+k)^2+2*(q+k)))^k := by
  let c := 2 * (((q:ℝ)+k)^2+2*(q+k))
  have a (s : ℕ) (h : s ≤ k) : massRate false q 0 s ≤ c^s := by
    induction s with
    | zero => simp [massRate]
    | succ s ih =>
      rw [massRate,pow_succ']
      apply mul_le_mul _ (ih (by omega)) (rate_nn ..) (by unfold c;positivity)
      simp only [branchRate,oldCount,Bool.false_eq_true,if_false,zero_add,Nat.cast_mul,
        Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow]
      have v : (s:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
      unfold c
      nlinarith
  exact a k le_rfl

theorem rate_growing (q k : ℕ) :
    massRate true q 0 k ≤ (4*(q:ℝ)+6)^k * k.factorial := by
  induction k with
  | zero => simp [massRate]
  | succ k ih =>
    rw [massRate,pow_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      show (4*(q:ℝ)+6)*(4*(q:ℝ)+6)^k*((k+1)*k.factorial) =
        ((4*(q:ℝ)+6)*(k+1))*((4*(q:ℝ)+6)^k*k.factorial) by ring]
    refine mul_le_mul ?_ ih (rate_nn ..) (by positivity)
    simp only [branchRate,oldCount,if_true,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith

-- REPORTS
end SK
end
end
#check SK.rate_nn
#print axioms SK.rate_nn
#check SK.rate_split
#print axioms SK.rate_split
#check SK.charged_history
#print axioms SK.charged_history
#check SK.rate_all
#print axioms SK.rate_all
#check SK.rate_growing
#print axioms SK.rate_growing
