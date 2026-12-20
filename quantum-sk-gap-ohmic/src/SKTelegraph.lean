module
public import SKLoops
public import ResolvedChapter

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
def trans (Γ t : ℝ) (x y : Cube n) :=
  ∏ i, Marked.poissonP (Γ*t) (x i) (y i)

theorem transition_total (Γ t : ℝ) (x : Cube n) :
    (∑ y, trans Γ t x y) = 1 := by
  unfold trans
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => Marked.poissonP (Γ*t) (x i) b)]
  simp_rw [Marked.poissonTransition, Marked.transitionSum, prod_const_one]

theorem transition_semigroup (Γ t u : ℝ) (x y : Cube n) :
    (∑ z, trans Γ t x z * trans Γ u z y) = trans Γ (t+u) x y := by
  unfold trans
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => Marked.poissonP (Γ*t) (x i) b * Marked.poissonP (Γ*u) b (y i))]
  simp_rw [Marked.poissonTransition,Marked.bridgeCompose]

theorem one_spin (Γ t : ℝ) (a b : Bool) :
    pair Γ t a b = Real.exp (Γ*t) * Marked.poissonP (Γ*t) a b := by
  rw [Marked.poissonTransition,Marked.step,Marked.rho,pair]
  have h : Real.exp (Γ*t) * Real.exp (-2*Γ*t) = Real.exp (t * -Γ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_comm t Γ, ← h]
  cases a <;> cases b <;> simp [Marked.sg] <;> ring

theorem trans_pos {Γ t : ℝ} (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (x y : Cube n) :
    0 ≤ trans Γ t x y := by
  apply prod_nonneg
  intro i _
  have e := pair_nn hΓ ht (x i) (y i)
  rw [one_spin] at e
  exact nonneg_of_mul_nonneg_right e (Real.exp_pos _)

theorem weight_split (g : Sample n) (Γ β h : ℝ) (x y : Cube n) :
    edge g Γ β h x y =
    Real.exp (n * (Γ*(β*h))) * (Real.exp (-(β*h) * energy g x) * trans Γ (β*h) x y) := by
  have c (a b : Bool) :
      pair (β*Γ) h a b = Real.exp (Γ*(β*h))*Marked.poissonP (Γ*(β*h)) a b := by
    rw [one_spin,show β*Γ*h=Γ*(β*h) by ring]
  simp only [edge,free,c,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,trans,
    Real.exp_nat_mul]
  rw [show h*(-β*energy g x) = -(β*h)*energy g x by ring]
  ring

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}

def tilt (g : Sample n) (Γ δ : ℝ) (x y : Cube n) :=
  Real.exp (-δ * energy g x) * trans Γ δ x y

theorem scale_link (E : Edge n) (c : ℝ) (k : ℕ) (x y : Cube n) :
    link (fun i j => c * E i j) k x y = c^k * link E k x y := by
  induction k generalizing x with
  | zero => simp [link,walk]
  | succ k ih =>
    rw [link_succ,link_succ,pow_succ,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih]
    ring

def pathArc (g : Sample n) (Γ β : ℝ) (k : ℕ) :=
  link (tilt g Γ (β*(k:ℝ)⁻¹)) k

def circle (g : Sample n) (Γ β t : ℝ) (k : ℕ) (p : Cube n × Cube n) :=
  pathArc g Γ (β-t) k p.1 p.2 * pathArc g Γ t k p.2 p.1

theorem kernel_scale (g : Sample n) (Γ β : ℝ) {k : ℕ} (hk : 0 < k) (x y : Cube n) :
    kernel g Γ β k x y = Real.exp (n*(Γ*β)) * pathArc g Γ β k x y := by
  have e : edge g Γ β (k:ℝ)⁻¹ =
      fun i j => Real.exp (n*(Γ*(β*(k:ℝ)⁻¹))) * tilt g Γ (β*(k:ℝ)⁻¹) i j := by
    funext i j
    exact weight_split _ _ _ _ _ _
  unfold kernel pathArc
  rw [e,scale_link,← Real.exp_nat_mul]
  have kp : 0 < (k:ℝ) := by positivity
  rw [show (k:ℝ) * (n*(Γ*(β*(k:ℝ)⁻¹))) = n*(Γ*β) by field_simp]

theorem loop_scale (g : Sample n) (Γ β t : ℝ) {k : ℕ} (hk : 0 < k) (p : Cube n × Cube n) :
    loop g Γ β t k p = Real.exp (n*(Γ*β)) * circle g Γ β t k p := by
  unfold loop circle
  rw [kernel_scale g Γ _ hk,kernel_scale g Γ _ hk,
    mul_mul_mul_comm,← Real.exp_add,show (n:ℝ)*(Γ*(β-t))+n*(Γ*t)=n*(Γ*β) by ring]

theorem normalized_tilt (g : Sample n) (Γ β t : ℝ) {k : ℕ} (hk : 0 < k) (p : Cube n × Cube n) :
    prob g Γ β t k p = circle g Γ β t k p / ∑ q, circle g Γ β t k q := by
  simp only [prob,mass,loop_scale g Γ β t hk,← mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem gaussian_SK (hn : 0 < n) (g : Sample n) {Γ : ℝ} (hΓ : 0 < Γ) (β t : ℝ) :
    Tendsto (fun k =>
      ((∑ p, (circle g Γ β t k p / ∑ q, circle g Γ β t k q) * overlap p.1 p.2 : ℝ) : ℂ))
      atTop (𝓝 (∫ x, kms β t x ∂response g Γ β)) := by
  apply (loop_to_spectrum hn g hΓ β t).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [normalized_tilt g Γ β t hk]

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open Matrix
variable {n : ℕ}

theorem trace_partition (g : Sample n) (Γ β t : ℝ) :
    Tendsto (mass g Γ β t) atTop (𝓝 (partition (basis (energy g) Γ) β)) := by
  have e := trace_limit ((trotter g Γ (β-t)).mul (trotter g Γ t))
  simp only [loop_trace,join,Complex.ofReal_sub,
    show -(β-t : ℂ) + -(t:ℂ) = -(β:ℂ) by ring] at e
  unfold H at e
  rw [Z_trace (basis (energy g) Γ)] at e
  exact (Complex.continuous_re.tendsto _).comp e

theorem circle_total_pos (g : Sample n) {Γ β t : ℝ} (ha : 0 ≤ Γ) (ht : 0 ≤ t) (hu : t ≤ β)
    {k : ℕ} (hk : 0 < k) : 0 < ∑ p, circle g Γ β t k p := by
  have h := mass_pos g ha ht hu k
  simp only [mass,loop_scale g Γ β t hk,← mul_sum] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

theorem pressure_limit (g : Sample n) {Γ β t : ℝ} (ha : 0 ≤ Γ) (ht : 0 ≤ t) (hu : t ≤ β) :
    Tendsto (fun k => (Real.log (∑ p, circle g Γ β t k p) + n*(Γ*β)) / n)
      atTop (𝓝 (Real.log (partition (basis (energy g) Γ) β) / n)) := by
  apply (((trace_partition g Γ β t).log (partition_pos _ _).ne').div_const _).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [mass,loop_scale g Γ β t hk,← mul_sum,
    Real.log_mul (Real.exp_pos _).ne' (circle_total_pos g ha ht hu hk).ne',Real.log_exp]
  rw [add_comm]

end SK
end
end

#check SK.transition_total
#print axioms SK.transition_total
#check SK.transition_semigroup
#print axioms SK.transition_semigroup
#check SK.one_spin
#print axioms SK.one_spin
#check SK.trans_pos
#print axioms SK.trans_pos
#check SK.weight_split
#print axioms SK.weight_split
#check SK.scale_link
#print axioms SK.scale_link
#check SK.kernel_scale
#print axioms SK.kernel_scale
#check SK.loop_scale
#print axioms SK.loop_scale
#check SK.normalized_tilt
#print axioms SK.normalized_tilt
#check SK.gaussian_SK
#print axioms SK.gaussian_SK
#check SK.trace_partition
#print axioms SK.trace_partition
#check SK.circle_total_pos
#print axioms SK.circle_total_pos
#check SK.pressure_limit
#print axioms SK.pressure_limit
