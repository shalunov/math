module

public import FrozenGreedy
public import ColdFeaturePhysics
public import Paper3.BallEntropy
public import Paper3.ActiveSites

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace Classical

namespace Paper3.FrozenUpper

variable {n : ℕ}

def initial (w : Paths n) : Spin n := fun i => (w i).1

theorem inactive_fixed (w : Paths n) (i : Fin n) (t : ℝ) (hi : (w i).2.1 = 0) :
    state w t i = initial w i := by
  simp [state,value,initial,hi]

theorem visit_distance (w : Paths n) (t : ℝ) :
    High.dist (state w t) (initial w) ≤ Cut.active w := by
  unfold High.dist Cut.active
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  by_contra hc
  exact hi (inactive_fixed w i t (by omega))

theorem occupied_distance (w : Paths n) (L : ℝ) (x : Spin n) (h : 0 < occupation L w x) :
    High.dist x (initial w) ≤ Cut.active w := by
  by_contra hn
  have hnever (t : ℝ) : state w t ≠ x := by
    intro he
    exact hn (he ▸ visit_distance w t)
  simp [occupation,hnever] at h

def tupleMean (p : ℕ) {k : ℕ} (xs : Fin k → Spin n) : EuclideanSpace ℝ (Word n p) :=
  (k:ℝ)⁻¹ • ∑ i, physical_feature p (xs i)

def tupleEnergy {p k : ℕ} (g : Couplings n p) (xs : Fin k → Spin n) :=
  (k:ℝ)⁻¹ * ∑ i, U g (xs i)

theorem state_discretization (hn : 0 < n) {p k : ℕ} (hk : 0 < k)
    (w : Paths n) (g : Couplings n p) {L A s : ℝ} (hL : 0 < L)
    (hA : 0 < A) (hbound : ∀ x, |U g x| ≤ A) (hcap : ‖meanFeature p L w‖ ≤ s) :
    ∃ xs : Fin k → Spin n,
       (∀ j, High.dist (xs j) (initial w) ≤ Cut.active w) ∧
       ‖tupleMean p xs‖ ≤ s + 2/Real.sqrt k ∧
       action L g w ≤ L*(tupleEnergy g xs + 2*A/Real.sqrt k) := by
  let a : Spin n → ℝ := fun x => occupation L w x / L
  have ha (x : Spin n) : 0 ≤ a x := div_nonneg (occupation_nonneg L w x) hL.le
  have hsum : ∑ x, a x = 1 := by
    simp only [a, ← sum_div, occupation_total hL.le, div_self hL.ne']
  have hc : centroid a (physical_feature p : Spin n → _) = meanFeature p L w := by
    simp [centroid,meanFeature,a,smul_sum,div_eq_inv_mul,mul_smul]
  have he : ∑ i : Spin n, a i * U g i = action L g w / L := by
    rw [action_visits,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    dsimp [a]
    ring
  obtain ⟨xs,hsup,hf,hE⟩ := joint_discretize a (physical_feature p) (U g) ha hsum
    (fun x => (feature_unit hn p x).le) hA hbound hk
  rw [hc] at hf
  rw [he] at hE
  refine ⟨xs,(fun j => occupied_distance w L _ ((div_pos_iff_of_pos_right hL).mp (hsup j))),?_,?_⟩
  · have hv := norm_le_norm_sub_add (tupleMean p xs) (meanFeature p L w)
    change ‖tupleMean p xs-meanFeature p L w‖ ≤ _ at hf
    linarith
  · have hh := (abs_le.mp hE).1
    have hdiv : action L g w / L ≤ tupleEnergy g xs + 2*A/Real.sqrt k := by
      unfold tupleEnergy
      linarith
    exact (div_le_iff₀ hL).mp hdiv |>.trans_eq (mul_comm _ _)

theorem sampled_mgf {p k : ℕ} (hn : 0 < n) (xs : Fin k → Spin n) {s : ℝ}
    (_hs : 0 ≤ s) (hcap : ‖tupleMean p xs‖ ≤ s) (t : ℝ) :
    (∫ g, Real.exp (t * tupleEnergy g xs) ∂disorder n p) ≤
       Real.exp ((n:ℝ)*t^2*s^2/4) := by
  have hm : ‖tupleMean p xs‖^2 = (k:ℝ)⁻¹^2 * (∑ i, ∑ j, overlap (xs i) (xs j) ^ p) := by
    unfold tupleMean
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,← real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [inner_sum,feature_gram hn p]
  have hi (g : Couplings n p) : t * tupleEnergy g xs = ∑ i, (t*(k:ℝ)⁻¹)*U g (xs i) := by
    rw [tupleEnergy,← mul_sum]; ring
  simp_rw [hi]
  rw [visitsLaplace,Real.exp_le_exp]
  have he : (n:ℝ)/4 * (∑ i, ∑ j, t*(k:ℝ)⁻¹ * (t*(k:ℝ)⁻¹) * overlap (xs i) (xs j) ^ p) =
      (n:ℝ)*t^2*‖tupleMean p xs‖^2/4 := by
    rw [hm]
    simp only [← mul_sum]
    ring
  rw [he]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hcap 2
  have hn' : (0:ℝ) ≤ n := by positivity
  have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)*t^2 by positivity)
  linarith

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.state_discretization
#print axioms Paper3.FrozenUpper.sampled_mgf

