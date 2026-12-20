module
public import SKOriginalPinTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK
variable {n : ℕ}

/-- Difference from a normalized two-clock smearing on the exact
    physical time windows. crossQ with coefficient one reads physical
    times. The same tape may occur in both coordinates. -/
theorem clone_pin_smear_le (κ : Measure (ℝ×ℝ)) [IsProbabilityMeasure κ]
    {β a b c e t s : ℝ}
    (ht : t∈Icc a b) (hs : s∈Icc c e)
    (hκ : ∀ᵐ x ∂κ,x.1∈Icc a b ∧ x.2∈Icc c e)
    (p r : History n) (hp : valid β 0 p.count p.tape) (hr : valid β 0 r.count r.tape) :
    |crossQ 1 p r (t,s)-(∫ x,crossQ 1 p r x ∂κ)| ≤
      2*(Jumps (Ioc a b) p:ℝ)/n+2*(Jumps (Ioc c e) r:ℝ)/n := by
  let R := crossQ 1 p r
  let d := 2*(Jumps (Ioc a b) p:ℝ)/n+2*(Jumps (Ioc c e) r:ℝ)/n
  have hi : Integrable R κ :=
    (integrable_const (1:ℝ)).mono' (cross_meas 1 p r).aestronglyMeasurable
      (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact cross_cap 1 p r x)
  have hd : ∀ᵐ x ∂κ, |R (t,s)-R x|≤d := by
    filter_upwards [hκ] with x hx
    simpa only [R,d,crossQ,one_mul] using original_pin_pair_le ht hx.1 hs hx.2 p r hp hr
  have he : Integrable (fun x=>R (t,s)-R x) κ := (integrable_const _).sub hi
  have hbar : (∫ x,R (t,s)-R x ∂κ)=R (t,s)-(∫ x,R x ∂κ) := by
    rw [integral_sub (f:=fun _=>R (t,s)) (g:=R) (integrable_const _) hi]
    simp
  change |R (t,s)-(∫ x,R x ∂κ)|≤d
  rw [← hbar,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbound := integral_mono_ae he.norm (integrable_const d) (hd.mono (fun x hx=>by change ‖R (t,s)-R x‖≤d; rwa [Real.norm_eq_abs]))
  simpa using hbound

theorem clone_pin_smear_cap (κ : Measure (ℝ×ℝ)) [IsProbabilityMeasure κ] (p r : History n) :
    |∫ x,crossQ 1 p r x ∂κ|≤1 := by
  have hi : Integrable (crossQ 1 p r) κ :=
    (integrable_const (1:ℝ)).mono' (cross_meas 1 p r).aestronglyMeasurable
      (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact cross_cap 1 p r x)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono hi.norm (integrable_const (1:ℝ))
    (fun x=>by rw [Real.norm_eq_abs]; exact cross_cap 1 p r x)
  simpa using h

/-- A mixed monomial in bounded overlap entries costs at most the
    sum of its degrees times the corresponding displacement, even
    when windows or replica labels repeat. -/
theorem clone_mixed_powers_modulus {ι : Type*} [Fintype ι]
    (x y : ι→ℝ) (k : ι→ℕ) (hx : ∀ i,|x i|≤1) (hy : ∀ i,|y i|≤1) :
    |(∏ i,x i ^ k i)-(∏ i,y i ^ k i)| ≤ ∑ i,(k i:ℝ)*|x i-y i| := by
  classical
  have hpow {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) (m : ℕ) :
      |a^m-b^m|≤(m:ℝ)*|a-b| := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ,pow_succ]
        have h0 := abs_add_le (a^m*(a-b)) (b*(a^m-b^m))
        rw [show a^m*(a-b)+b*(a^m-b^m)=a^m*a-b^m*b by ring,abs_mul,abs_mul] at h0
        have h1 := mul_le_of_le_one_left (abs_nonneg (a-b)) (show |a^m|≤1 from by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) ha)
        have h2 := mul_le_of_le_one_left (abs_nonneg (a^m-b^m)) hb
        rw [Nat.cast_succ]
        linarith only [h0,h1,h2,ih]
  have hprod (J : Finset ι) (a : ι→ℝ) (ha : ∀ i,|a i|≤1) :
      |∏ i∈J,a i^k i|≤1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (ha i))
  have hmain (J : Finset ι) :
      |(∏ i∈J,x i ^ k i)-(∏ i∈J,y i ^ k i)| ≤ ∑ i∈J,(k i:ℝ)*|x i-y i| := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
        rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
        let A := ∏ j∈J,x j^k j
        let B := ∏ j∈J,y j^k j
        change |x i^k i*A-y i^k i*B|≤_
        have h0 := abs_add_le ((x i^k i-y i^k i)*A) (y i^k i*(A-B))
        rw [show (x i^k i-y i^k i)*A+y i^k i*(A-B)=x i^k i*A-y i^k i*B by ring,
          abs_mul,abs_mul] at h0
        have h1 := mul_le_of_le_one_right (abs_nonneg (x i^k i-y i^k i)) (hprod J x hx)
        have h2 := mul_le_of_le_one_left (abs_nonneg (A-B)) (show |y i^k i|≤1 from by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy i))
        linarith only [h0,h1,h2,ih,hpow (hx i) (hy i) (k i)]
  exact hmain univ

end SK
end
end
#print axioms SK.clone_pin_smear_le
#print axioms SK.clone_pin_smear_cap
#print axioms SK.clone_mixed_powers_modulus
