module
public import SKPressure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}

theorem walk_split (g : Sample n) (Γ β h : ℝ) (k : ℕ) (z : Fin k → Cube n)
    (x y : Cube n) :
    walk (tilt g Γ (β*h)) k z x y =
      walk (trans Γ (β*h)) k z x y *
      Real.exp (actionD (fun _ => h) β z g + -(β*h)*(energy g x - energy g y)) := by
  induction k generalizing x with
  | zero =>
    by_cases e : x = y <;> simp [walk,e,actionD]
  | succ k ih =>
    change tilt g Γ (β*h) x (z 0) * walk _ k (Fin.tail z) (z 0) y =
      trans Γ (β*h) x (z 0) * walk _ k (Fin.tail z) (z 0) y * _
    rw [ih,tilt,actionD,actionD,Fin.sum_univ_succ]
    simp only [Fin.tail]
    rw [show h * (-β * energy g (z 0)) + (∑ i : Fin k, h * (-β * energy g (z i.succ))) +
        -(β*h)*(energy g x - energy g y) =
        -(β*h)*energy g x + ((∑ i : Fin k, h * (-β * energy g (z i.succ))) +
          -(β*h)*(energy g (z 0) - energy g y)) by ring, Real.exp_add (-(β*h)*energy g x)]
    ring

abbrev Loops (n k : ℕ) := Cube n × (Fin k → Cube n)

def priorWeight (Γ β : ℝ) {k : ℕ} (p : Loops n k) :=
  walk (trans Γ (β*(k:ℝ)⁻¹)) k p.2 p.1 p.1

theorem walk_nn {E : Edge n} (he : ∀ i j, 0 ≤ E i j) {k : ℕ}
    (z : Fin k → Cube n) (x y : Cube n) : 0 ≤ walk E k z x y := by
  induction k generalizing x with
  | zero =>
    change 0 ≤ if x = y then (1:ℝ) else 0
    split <;> simp
  | succ k ih => exact mul_nonneg (he _ _) (ih (Fin.tail z) _)

theorem prior_nn {Γ β : ℝ} (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β) {k : ℕ} (p : Loops n k) :
    0 ≤ priorWeight Γ β p := walk_nn (trans_pos hΓ (by positivity)) _ _ _

def meshZ (g : Sample n) (Γ β : ℝ) (k : ℕ) :=
  ∑ p : Loops n k, priorWeight Γ β p *
    original (fun _ => (k:ℝ)⁻¹) β 0 g p.2

theorem meshZ_eq (g : Sample n) (Γ β : ℝ) (k : ℕ) :
    meshZ g Γ β k = ∑ x, pathArc g Γ β k x x := by
  unfold meshZ
  rw [Fintype.sum_prod_type]
  simp only [pathArc,link,walk_split,sub_self,mul_zero,add_zero,priorWeight,
    original,pairing,Pi.zero_apply,zero_mul,sum_const_zero]

theorem partition_link (g : Sample n) (Γ β : ℝ) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (slices g Γ β k) = ((Real.exp (n*(Γ*β)) * meshZ g Γ β k : ℝ) : ℂ) := by
  rw [meshZ_eq,mul_sum,Complex.ofReal_sum]
  unfold Matrix.trace
  apply sum_congr rfl
  intro x _
  rw [← kernel_scale g Γ β hk]
  exact path_sum _ _ _ _ _ _ _

theorem partition_loop_limit (g : Sample n) (Γ β : ℝ) :
    Tendsto (fun k => Real.exp (n*(Γ*β)) * meshZ g Γ β k) atTop
      (𝓝 (partition (basis (energy g) Γ) β)) := by
  have e := trace_limit (trotter g Γ β)
  rw [H,Z_trace (basis (energy g) Γ)] at e
  have v := (Complex.continuous_re.tendsto _).comp e
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact congrArg Complex.re (partition_link g Γ β hk)

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
theorem free_compose (Γ δ : ℝ) (k : ℕ) (x y : Cube n) :
    link (trans Γ δ) k x y = trans Γ (k*δ) x y := by
  induction k generalizing x with
  | zero =>
    have h (a b : Bool) : Marked.poissonP (Γ*((0:ℕ)*δ)) a b =
        if a=b then 1 else 0 := by
      rw [Marked.poissonTransition]
      cases a <;> cases b <;>
        norm_num [Marked.step,Marked.sg,Marked.rho]
    change (∑ _z : Fin 0 → Cube n, if x=y then (1:ℝ) else 0) = _
    unfold trans
    simp only [h,prod_boole]
    simp [funext_iff]
  | succ k ih =>
    rw [link_succ]
    simp_rw [ih, transition_semigroup]
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]

def freeZ (n : ℕ) (Γ β : ℝ) := (1 + Real.exp (-2*Γ*β)) ^ n

theorem base_sum (n : ℕ) (Γ β : ℝ) {k : ℕ} (hk : 0 < k) :
    (∑ p : Loops n k, priorWeight Γ β p) = freeZ n Γ β := by
  rw [Fintype.sum_prod_type]
  change (∑ x : Cube n, link (trans Γ (β*(k:ℝ)⁻¹)) k x x) = _
  have hd (x : Cube n) : trans Γ β x x = ((1+Real.exp (-2*Γ*β))/2)^n := by
    have e (b : Bool) : Marked.poissonP (Γ*β) b b = (1+Real.exp (-2*Γ*β))/2 := by
      cases b <;> simp [Marked.poissonTransition,Marked.step,Marked.rho,Marked.sg]
    simp [trans,e,div_pow]
  have hk' : 0 < (k : ℝ) := by positivity
  simp_rw [free_compose,show (k:ℝ)*(β*(k:ℝ)⁻¹)=β by field_simp,hd]
  simp [Cube,freeZ,div_pow]
  field_simp

def correctedZ (g : Sample n) (Γ β : ℝ) (k : ℕ) (L : Fin k × Fin k → ℝ) :=
  marked (fun _ => (k:ℝ)⁻¹) β (fun p : Loops n k => p.2) (priorWeight Γ β) L g

theorem correctedZ_mean (hn : 0 < n) (Γ β : ℝ) {k : ℕ} (hk : 0 < k) :
    (∫ g, correctedZ g Γ β k 0 ∂disorder n) = freeZ n Γ β := by
  unfold correctedZ
  rw [marked_mean hn]
  simp only [pairing,Pi.zero_apply,zero_mul,mul_zero,sum_const_zero, Real.exp_zero,mul_one]
  exact base_sum _ _ _ hk

def atCenter (g : Sample n) (Γ β : ℝ) (k : ℕ) (D : Fin k × Fin k → ℝ) :=
  Real.exp (-(costD n β * pairing (fun _ => (k:ℝ)⁻¹) D D)) *
    correctedZ g Γ β k (shifted β 0 D)

theorem contact_lower (g : Sample n) {Γ β : ℝ} (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β) (k : ℕ)
    (D : Fin k × Fin k → ℝ) : atCenter g Γ β k D ≤ meshZ g Γ β k :=
  pressure_lower (w := fun _ => (k:ℝ)⁻¹) (fun _ => by positivity)
    β 0 D g (fun p : Loops n k => p.2) (prior_nn hΓ hβ)

theorem contact_cover (g : Sample n) {Γ β : ℝ} (hΓ : 0 ≤ Γ) (hβ : 0 ≤ β) (k : ℕ)
    {J : Type} [Fintype J] (D : J → Fin k × Fin k → ℝ) (δ : ℝ)
    (cover : ∀ z : Fin k → Cube n, ∃ j, distD (fun _ => (k:ℝ)⁻¹) (diagonalD z) (D j) ≤ δ) :
    meshZ g Γ β k ≤ Real.exp (costD n β * δ) * ∑ j, atCenter g Γ β k (D j) :=
  pressure_upper _ β 0 g (fun p : Loops n k => p.2) (prior_nn hΓ hβ) D δ
    (fun p => cover p.2)

end SK
end
end

#check SK.walk_split
#print axioms SK.walk_split
#check SK.walk_nn
#print axioms SK.walk_nn
#check SK.prior_nn
#print axioms SK.prior_nn
#check SK.meshZ_eq
#print axioms SK.meshZ_eq
#check SK.partition_link
#print axioms SK.partition_link
#check SK.partition_loop_limit
#print axioms SK.partition_loop_limit
#check SK.free_compose
#print axioms SK.free_compose
#check SK.base_sum
#print axioms SK.base_sum
#check SK.correctedZ_mean
#print axioms SK.correctedZ_mean
#check SK.contact_lower
#print axioms SK.contact_lower
#check SK.contact_cover
#print axioms SK.contact_cover
