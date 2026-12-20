module
public import SKColdCurrentRetardedDerivative
public import SKColdExteriorRetardedTail
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Filter Topology Set Finset
open scoped ENNReal Classical BigOperators

namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

/-- Integrate the exact original zero-field Lebowitz derivative. GKS
bounds both intermediate rows by their values in the original full graph. -/
theorem retarded_variation_le_full_rows (src dst : E → V) {L J : E → ℝ}
    (hL : ∀ e,0≤L e) (hJ : ∀ e,0≤J e) (a b : V) :
    spinExpect (bondAction src dst (fun e=>L e+J e)) (endpointParity a b) -
      spinExpect (bondAction src dst L) (endpointParity a b) ≤
        ∑ e : E,J e *
          (spinExpect (bondAction src dst (fun e=>L e+J e)) (endpointParity b (dst e)) *
            spinExpect (bondAction src dst (fun e=>L e+J e)) (endpointParity (src e) a) +
          spinExpect (bondAction src dst (fun e=>L e+J e)) (endpointParity a (dst e)) *
            spinExpect (bondAction src dst (fun e=>L e+J e)) (endpointParity (src e) b)) := by
  let A := endpointParity a b
  let f (t : ℝ) := spinExpect (bondAction src dst (retardedInterp L J t)) A
  have hf (t : ℝ) := retarded_expect_hasDerivAt src dst L J A t
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope f (show (0:ℝ)<1 by norm_num)
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
  have h0 : f 0 = spinExpect (bondAction src dst L) A := by
    have e : retardedInterp L J 0=L := by funext e; simp [retardedInterp]
    simp only [f,e]
  have h1 : f 1 = spinExpect (bondAction src dst (fun e=>L e+J e)) A := by
    have e : retardedInterp L J 1=(fun e=>L e+J e) := by funext e; simp [retardedInterp]
    simp only [f,e]
  have hd : deriv f t =
      spinExpect (bondAction src dst (fun e=>L e+J e)) A -
      spinExpect (bondAction src dst L) A := by
    simpa only [h0,h1,sub_zero,div_one] using hder
  rw [← hd]
  apply (retarded_deriv_twoPoint_le src dst hL hJ ht.1.le a b).trans
  have hpos (e : E) : 0≤retardedInterp L J t e :=
    add_nonneg (hL _) (mul_nonneg ht.1.le (hJ _))
  have hle (e : E) : retardedInterp L J t e≤L e+J e := by
    unfold retardedInterp
    exact add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le (hJ e))
  have H (u v : V) := originalSpin_expect_boundary_delete src dst hpos hle (endpointParity u v)
  have H0 (u v : V) :
      0≤spinExpect (bondAction src dst (retardedInterp L J t)) (endpointParity u v) :=
    div_nonneg (originalSpinPartition_nonneg src dst hpos _) (spinPartition_empty_pos _).le
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left
    (add_le_add
      (mul_le_mul (H b (dst e)) (H (src e) a) (H0 _ _) ((H0 _ _).trans (H _ _)))
      (mul_le_mul (H a (dst e)) (H (src e) b) (H0 _ _) ((H0 _ _).trans (H _ _)))) (hJ e)

end SKCold.Current

namespace SKCold.Winding

/-- Recenter the second covariance row without losing its ordinary-time
tail bound. This works for every integer mark, positive or negative. -/
theorem shifted_tail_le (h R : ℝ) (z : ℤ) (H : ℤ→ℝ≥0∞) :
    tail h R (fun j=>H (j-z))≤tail h (R-|h*(z:ℝ)|) H := by
  unfold tail
  rw [← (Equiv.addRight z).tsum_eq (fun i : ℤ=>if R < |h*(i:ℝ)| then H (i-z) else 0)]
  apply ENNReal.tsum_le_tsum
  intro i
  change (if R < |h*((i+z:ℤ):ℝ)| then H (i+z-z) else 0)≤_
  rw [add_sub_cancel_right]
  split_ifs with ha hb
  · exact le_rfl
  · exfalso
    have hcast : h*((i+z:ℤ):ℝ)=h*(i:ℝ)+h*(z:ℝ) := by push_cast; ring
    rw [hcast] at ha
    have ht := abs_add_le (h*(i:ℝ)) (h*(z:ℝ))
    exact hb (by linarith)
  · exact zero_le
  · exact le_rfl

/-- Two-tail estimate with both actual translated rows bounded by the
same renewal envelope. The h normalization agrees with Replay11. -/
theorem exterior_retarded_translated_rows {h R : ℝ} (hh : 0<h) (z : ℤ)
    (K F G H : ℤ→ℝ≥0∞)
    (hF : ∀ i,F i≤ENNReal.ofReal h) (hG : ∀ i,G i≤ENNReal.ofReal h)
    (hFH : ∀ i,F i≤H i) (hGH : ∀ i,G i≤H (i-z)) :
    (∑' i : ℤ,∑' j : ℤ,
      (if R < |h*(i:ℝ)| ∨ R < |h*(j:ℝ)| then (1:ℝ≥0∞) else 0)*
        (K (i-j)*F i*G j/ENNReal.ofReal h)) ≤
      mass K*(tail h R H+tail h (R-|h*(z:ℝ)|) H) := by
  refine (exterior_retarded_row_bound hh K F G hF hG).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le)
  · unfold tail
    exact ENNReal.tsum_le_tsum fun i=>by split_ifs; exacts [hFH i,le_rfl]
  · apply le_trans _ (shifted_tail_le h R z H)
    unfold tail
    exact ENNReal.tsum_le_tsum fun i=>by split_ifs; exacts [hGH i,le_rfl]

end SKCold.Winding
end

#print axioms SKCold.Current.retarded_variation_le_full_rows
#print axioms SKCold.Winding.shifted_tail_le
#print axioms SKCold.Winding.exterior_retarded_translated_rows
