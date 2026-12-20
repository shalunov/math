module

public import SKR102OriginalLabeledSpinOperator
public import SKRealSpectralHeat

@[expose] public section


noncomputable section
open Micro Finset
open scoped BigOperators ENNReal InnerProductSpace lp Classical

namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J : Type*}

set_option maxHeartbeats 1000000

/-- Exact original ±1 spin reading, in the unshifted spin coordinate. -/
def r102FilmBoolSign (x : Cube n) (i : Fin n) : ℝ := if x i then -1 else 1

/-- The original SK film's fieldSum, written on its literal Boolean cube. -/
def r102FilmFieldSum (v x : Cube n) : ℝ :=
  ∑ i,r102FilmBoolSign x i*r102FilmBoolSign v i

theorem r102_film_labeled_signed_change (i : Fin n) (v x : Cube n) :
    r102FilmFieldSum v x-r102FilmFieldSum v (Micro.flip i x) =
      2*(r102FilmBoolSign x i*r102FilmBoolSign v i) := by
  rw [r102FilmFieldSum,r102FilmFieldSum,← sum_sub_distrib,sum_eq_single i]
  · cases h : x i <;> cases j : v i <;>
      norm_num [r102FilmBoolSign,Micro.flip,h,j]
  · intro j _ hj
    simp [r102FilmBoolSign,Micro.flip,hj]
  · simp

def filmGaugeWeight (v : Cube n) (h : ℝ) (p : R102SpinOccupation n J) : ℝ :=
  Real.exp (h*r102FilmFieldSum v p.1)

def filmGaugeCap (v : Cube n) (h : ℝ) : ℝ :=
  ∑ x : Cube n, Real.exp (h*r102FilmFieldSum v x)

theorem film_gauge_cap_nonneg (v : Cube n) (h : ℝ) : 0≤filmGaugeCap v h :=
  sum_nonneg (fun _ _=>(Real.exp_pos _).le)

theorem film_gauge_weight_bound (v : Cube n) (h : ℝ) (p : R102SpinOccupation n J) :
    |filmGaugeWeight v h p|≤filmGaugeCap v h := by
  rw [filmGaugeWeight,abs_of_pos (Real.exp_pos _),filmGaugeCap]
  exact single_le_sum (f:=fun x : Cube n=>Real.exp (h*r102FilmFieldSum v x))
    (fun _ _=>(Real.exp_pos _).le) (mem_univ p.1)

/-- Exact bounded gauge on the full original spin/bath space: only the
unshifted spin label enters its multiplier; no occupation is truncated. -/
def r102FilmGaugeOp (v : Cube n) (h : ℝ) : R102SpinBath n J →L[ℝ] R102SpinBath n J :=
  realDiagonal (filmGaugeWeight v h) (filmGaugeCap v h)
    (film_gauge_cap_nonneg v h) (film_gauge_weight_bound v h)

theorem r102_film_gauge_at (v : Cube n) (h : ℝ) (u : R102SpinBath n J)
    (p : R102SpinOccupation n J) :
    r102FilmGaugeOp v h u p = Real.exp (h*r102FilmFieldSum v p.1)*u p := rfl

theorem r102_film_gauge_comp (v : Cube n) (h k : ℝ) :
    (r102FilmGaugeOp (J:=J) v h).comp (r102FilmGaugeOp v k) = r102FilmGaugeOp v (h+k) := by
  ext u : 1
  apply lp.ext
  funext p
  rw [ContinuousLinearMap.comp_apply,r102_film_gauge_at,r102_film_gauge_at,r102_film_gauge_at,
    ←mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem r102_film_gauge_zero (v : Cube n) :
    r102FilmGaugeOp (J:=J) v 0 = ContinuousLinearMap.id ℝ (R102SpinBath n J) := by
  ext u : 1
  apply lp.ext
  funext p
  rw [r102_film_gauge_at,ContinuousLinearMap.id_apply,zero_mul,Real.exp_zero,one_mul]

theorem r102_film_gauge_selfAdjoint (v : Cube n) (h : ℝ) :
    IsSelfAdjoint (r102FilmGaugeOp (J:=J) v h) := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro u w
  change inner ℝ (r102FilmGaugeOp v h u) w = inner ℝ u (r102FilmGaugeOp v h w)
  simp only [lp.inner_eq_tsum,r102_film_gauge_at,Real.inner_apply]
  apply tsum_congr
  intro p
  ring

/-- The genuine labeled X_i, conjugated by the bounded genuine physical
spin gauge; the two occurrences of the spin rewrite refer to the exact
same occupation coordinate. -/
theorem r102_film_twisted_flip_at (v : Cube n) (h : ℝ) (i : Fin n)
    (u : R102SpinBath n J) (p : R102SpinOccupation n J) :
    r102FilmGaugeOp v h (r102LabeledSpinFlip i (r102FilmGaugeOp v (-h) u)) p =
      Real.exp (h*(r102FilmFieldSum v p.1-r102FilmFieldSum v (Micro.flip i p.1)))*
        r102LabeledSpinFlip i u p := by
  rw [r102_film_gauge_at,r102_labeled_spin_flip_at,r102_film_gauge_at,r102_labeled_spin_flip_at,
    r102_labeled_spin_index_flip_apply,←mul_assoc,←Real.exp_add]
  congr 2
  ring

private theorem film_gauge_coshsum (v x : Cube n) (h : ℝ) (i : Fin n) :
    Real.exp (h*(r102FilmFieldSum v x-r102FilmFieldSum v (Micro.flip i x)))+
      Real.exp ((-h)*(r102FilmFieldSum v x-r102FilmFieldSum v (Micro.flip i x))) =
      2*Real.cosh (2*h) := by
  rw [r102_film_labeled_signed_change i v x,neg_mul]
  have hc : r102FilmBoolSign x i*r102FilmBoolSign v i = 1 ∨ r102FilmBoolSign x i*r102FilmBoolSign v i = -1 := by
    cases f : x i <;> cases g : v i <;> norm_num [r102FilmBoolSign,f,g]
  rcases hc with e|e
  · rw [e,mul_one,show h*2=2*h by ring,Real.cosh_eq]
    ring
  · rw [e,mul_neg,mul_one,show h*(-2)=-(2*h) by ring,neg_neg,Real.cosh_eq]
    ring

/-- Exact Hermitian-part spin contribution on every bath vector. It is
the uniform physical Γ cosh(2h) flip rate, not a norm bound on a truncated
oscillator matrix. -/
theorem r102_film_twisted_transverse_pair (v : Cube n) (h Γ : ℝ)
    (u : R102SpinBath n J) :
    r102FilmGaugeOp v h (r102OriginalTransverseInsertion Γ (r102FilmGaugeOp v (-h) u))+
      r102FilmGaugeOp v (-h) (r102OriginalTransverseInsertion Γ (r102FilmGaugeOp v h u)) =
      (2:ℝ) • r102OriginalTransverseInsertion (Γ*Real.cosh (2*h)) u := by
  apply lp.ext
  funext p
  simp only [r102OriginalTransverseInsertion,smul_apply,_root_.sum_apply,
    map_smul,map_sum,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_sum,Pi.add_apply,Pi.smul_apply,
    Finset.sum_apply,smul_eq_mul]
  rw [←mul_add,←Finset.sum_add_distrib]
  have E (i : Fin n) :
      r102FilmGaugeOp v h (r102LabeledSpinFlip i (r102FilmGaugeOp v (-h) u)) p+
        r102FilmGaugeOp v (-h) (r102LabeledSpinFlip i (r102FilmGaugeOp v h u)) p =
        (2*Real.cosh (2*h))*r102LabeledSpinFlip i u p := by
    have hm := r102_film_twisted_flip_at v (-h) i u p
    rw [neg_neg] at hm
    rw [r102_film_twisted_flip_at v h i u p,hm,←add_mul,film_gauge_coshsum]
  simp_rw [E,←Finset.mul_sum]
  ring

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.r102_film_twisted_flip_at
#print axioms SK.PhysicalRenewal.Mehl.r102_film_twisted_transverse_pair
