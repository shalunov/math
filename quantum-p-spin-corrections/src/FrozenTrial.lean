module

public import Paper3.Grouping
public import Paper3.RealBasis
@[expose] public section

noncomputable section
open Finset Matrix
namespace Paper3.FrozenTrial
variable {n p : ℕ}
def localAmp (m : ℝ) (y b : Bool) : ℝ := if b = y then Real.sqrt (1-m) else Real.sqrt m
def amp (m : ℝ) (y x : Spin n) : ℝ := ∏ i, localAmp m (y i) (x i)
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem factor (f : Fin n → Bool → ℝ) : (∑ x : Spin n, ∏ i, f i (x i)) = ∏ i, ∑ b, f i b := by
  exact (Fintype.prod_sum (κ:=fun _ : Fin n => Bool) f).symm

theorem local_norm {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Bool) :
    ∑ b, localAmp m y b ^ 2 = 1 := by
  cases y <;> simp [localAmp, Real.sq_sqrt h.1, Real.sq_sqrt (sub_nonneg.mpr h.2)]

theorem local_spin {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Bool) :
    ∑ b, localAmp m y b ^ 2 * sgn b = (1-2*m)*sgn y := by
  cases y <;> simp [localAmp, sgn, Real.sq_sqrt h.1, Real.sq_sqrt (sub_nonneg.mpr h.2)] <;> ring

theorem norm_sq {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Spin n) : ∑ x, amp m y x ^ 2 = 1 := by
  simp only [amp, ← Finset.prod_pow]
  rw [factor (fun i b => localAmp m (y i) b ^ 2)]
  simp only [local_norm h, Finset.prod_const_one]

theorem magnetization {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Spin n) (s : Finset (Fin n)) :
    ∑ x, amp m y x ^ 2 * ∏ i ∈ s, spin x i = (1-2*m)^s.card * ∏ i ∈ s, spin y i := by
  let f : Fin n → Bool → ℝ := fun i b => localAmp m (y i) b ^ 2 * if i ∈ s then sgn b else 1
  have hx (x : Spin n) : amp m y x ^ 2 * ∏ i ∈ s, spin x i = ∏ i, f i (x i) := by
    simp only [f, amp, Finset.prod_mul_distrib, Finset.prod_pow, Fintype.prod_ite_mem]
    rfl
  have hf (i : Fin n) : (∑ b, f i b) = if i ∈ s then (1-2*m)*spin y i else 1 := by
    by_cases hi : i ∈ s
    · simpa [f,hi,spin,sgn] using local_spin h (y i)
    · simpa only [f,hi,if_false,mul_one] using local_norm h (y i)
  simp_rw [hx]
  rw [factor]
  simp_rw [hf]
  rw [Fintype.prod_ite_mem,Finset.prod_mul_distrib]
  simp

theorem spin_flip {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Spin n) (i : Fin n) :
    ∑ x, amp m y x * amp m y (flip i x) = 2 * Real.sqrt (m*(1-m)) := by
  let f : Fin n → Bool → ℝ := fun j b => localAmp m (y j) b * localAmp m (y j) (if j = i then !b else b)
  have hx (x : Spin n) : amp m y x * amp m y (flip i x) = ∏ j, f j (x j) := by simp [amp,flip,f,prod_mul_distrib]
  have hf (j : Fin n) : (∑ b, f j b) = if j = i then 2 * Real.sqrt (m*(1-m)) else 1 := by
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl,Real.sqrt_mul h.1]
      cases hy : y i <;> simp [f,hy,localAmp] <;> ring
    · simpa [f,hj,← sq] using local_norm h (y j)
  simp_rw [hx]
  rw [factor]; simp_rw [hf]; simp

theorem distinct_field {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Spin n)
    (v : Distinct.Groups n p → ℝ) :
    (∑ x, amp m y x ^ 2 * (∑ s, v s * ∏ i ∈ s.val, spin x i)) =
      (1-2*m)^p * (∑ s, v s * ∏ i ∈ s.val, spin y i) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [mul_left_comm (amp _ _ _ ^ 2) (v s), ← Finset.mul_sum, magnetization h, s.property]
  ring

theorem flip_sum {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Spin n) :
    (∑ x, amp m y x * ((transverse n).mulVec (amp m y) x)) =
        n * (2 * Real.sqrt (m*(1-m))) := by
  have hm (x : Spin n) : (transverse n).mulVec (amp m y) x = ∑ i, amp m y (flip i x) := by
    simp only [Matrix.mulVec, dotProduct, transverse, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  simp_rw [hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [spin_flip h]

theorem coefficient_lower (p : ℕ) {a Γ t : ℝ} (ha : 0 ≤ a) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t)
    (hts : t^2 ≤ 1/2) :
    a * (1-2*p*t^2) + 2*Γ*t*(1-t^2) ≤
      a*(1-2*t^2)^p + 2*Γ*Real.sqrt (t^2*(1-t^2)) := by
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -(2*t^2) by linarith) p
  have hbase : (1-2*(p:ℝ)*t^2) ≤ (1-2*t^2)^p := by
    rw [show 1-2*t^2 = 1 + -(2*t^2) by ring]
    refine le_trans (le_of_eq ?_) hb
    ring
  have hs : 0 ≤ 1-t^2 := by linarith
  have hsq := Real.sq_sqrt hs
  have hr : 1-t^2 ≤ Real.sqrt (1-t^2) := by
    have hz : (1-t^2)^2 ≤ 1-t^2 := by nlinarith [mul_nonneg (sq_nonneg t) hs]
    nlinarith [Real.sqrt_nonneg (1-t^2)]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  exact add_le_add (mul_le_mul_of_nonneg_left hbase ha)
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hΓ) ht))

theorem trace_exp_ge_trial {B : Cut.Mat n} (hB : B.IsHermitian) (v : Spin n → ℝ)
    (hv : Cut.energy v = 1) : Real.exp (Cut.form B v) ≤ (NormedSpace.exp B).trace := by
  let w := fun i => (Cut.dot v (Cut.col hB i)) ^ 2
  have hsum : ∑ i, w i = 1 := (Cut.parseval_sq hB v).trans hv
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (univ : Finset (Spin n)) hB.eigenvalues univ_nonempty
  have hE : Cut.form B v ≤ hB.eigenvalues j := by
    rw [← Cut.expansion hB v]
    calc
      ∑ i, (Cut.dot v (Cut.col hB i))^2 * hB.eigenvalues i ≤ ∑ i, w i * hB.eigenvalues j :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (sq_nonneg _)
      _ = _ := by rw [← sum_mul,hsum,one_mul]
  rw [Paper3.trExp hB]
  exact (Real.exp_le_exp.mpr hE).trans (single_le_sum (f:=fun i => Real.exp (hB.eigenvalues i))
    (fun i _ => (Real.exp_pos _).le) hj)

theorem physical_distinct_field {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Spin n)
    (g : Distinct.Groups n p → ℝ) :
    (∑ x, amp m y x^2 * U (Distinct.liftSet g) x) = (1-2*m)^p * U (Distinct.liftSet g) y := by
  let v : Distinct.Groups n p → ℝ := fun s => Real.sqrt (p.factorial:ℝ) * radial n p * g s
  have he (x : Spin n) : U (Distinct.liftSet g) x = ∑ s, v s * ∏ i ∈ s.val, spin x i := by
    rw [Distinct.distinct_U]
    apply sum_congr rfl
    intro s _
    unfold v
    ring
  simpa only [he] using distinct_field h y v

theorem physical_trace {m : ℝ} (h : m ∈ Set.Icc (0:ℝ) 1) (y : Spin n)
    (g : Distinct.Groups n p → ℝ) (β Γ : ℝ) :
    Real.exp (β*((1-2*m)^p * U (Distinct.liftSet g) y + Γ * (n * (2*Real.sqrt (m*(1-m)))))) / 2^n
       ≤ Z β Γ (Distinct.liftSet g) := by
  let v := amp m y
  let q := Distinct.liftSet g
  have he : Cut.energy v = 1 := norm_sq h y
  have hb : gibbs β Γ q = β • (Matrix.diagonal (U q) + Γ • transverse n) := by
    change (-β) • (-(Matrix.diagonal (U q) + Γ • transverse n)) = _
    rw [neg_smul,smul_neg,neg_neg]
  have hx (x : Spin n) : v x * (gibbs β Γ q *ᵥ v) x =
      β * (v x ^ 2 * U q x + Γ*(v x * (transverse n *ᵥ v) x)) := by
    simp only [hb, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    ring
  have hf : Cut.form (gibbs β Γ q) v = β * ((1-2*m)^p * U q y + Γ * (n * (2*Real.sqrt (m*(1-m))))) := by
    unfold Cut.form Cut.dot
    simp_rw [hx]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,physical_distinct_field h y g,flip_sum h y]
  unfold Z
  exact div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr hf.ge).trans
    (trace_exp_ge_trial (gibbs_symm β Γ q) v he)) (by positivity)
#print axioms physical_trace

theorem optimized_lower (p : ℕ) {a Γ : ℝ} (hp : 0 < p) (ha : 0 < a) (hΓ : 0 ≤ Γ)
    (hsmall : (Γ / (2*a*p))^2 ≤ 1/2) :
    a + Γ^2/(2*a*p) - Γ^4/(4*a^3*(p:ℝ)^3) ≤
    a*(1-2*(Γ/(2*a*p))^2)^p + 2*Γ*Real.sqrt ((Γ/(2*a*p))^2*(1-(Γ/(2*a*p))^2)) := by
  have h := coefficient_lower p ha.le hΓ (t:=Γ/(2*a*p)) (by positivity) hsmall
  refine le_trans (le_of_eq ?_) h
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [ha.ne',hp']; ring

#print axioms optimized_lower
#print axioms trace_exp_ge_trial
#print axioms physical_distinct_field

#print axioms coefficient_lower
#print axioms flip_sum
#print axioms distinct_field
#print axioms spin_flip
end Paper3.FrozenTrial
