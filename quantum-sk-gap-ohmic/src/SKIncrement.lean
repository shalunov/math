module
public import SKActivity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}

theorem series_pair (a h : ℝ) (i j : Bool) :
    HasSum (fun m : ℕ => (if Marked.nextBit m i = j then (1:ℝ) else 0) *
      ((h*a)^m / m.factorial)) (pair a h i j) := by
  have e (z : ℝ) : HasSum (fun m : ℕ => z^m / (m.factorial:ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp _
  have b : (if i = j then (1 : ℝ) else -1) = Marked.sg i * Marked.sg j := by
    cases i <;> cases j <;> norm_num [Marked.sg]
  unfold pair
  rw [b,mul_neg]
  apply ((e (h*a)).add ((e (-(h*a))).mul_left (Marked.sg i * Marked.sg j))).div_const 2 |>.congr_fun
  intro m
  rw [Marked.parityP,neg_eq_neg_one_mul (h*a),mul_pow]
  ring

def diff (a b : Bool) : ℝ := if a = b then 0 else 1
def count (x y : Cube n) := ∑ i, diff (x i) (y i)

theorem tilt_pair {a h u : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hu : 0 ≤ u) (i j : Bool) :
    Real.exp (u*diff i j) * pair a h i j ≤ pair (a*Real.exp u) h i j := by
  refine hasSum_le ?_ ((series_pair a h i j).mul_left _) (series_pair (a*Real.exp u) h i j)
  intro m
  split
  · next hbit =>
    have hm : diff i j ≤ m := by
      cases m with
      | zero => simp [Marked.nextBit] at hbit; simp [diff,hbit]
      | succ m => unfold diff; split <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    simp only [one_mul,← mul_assoc, mul_pow]
    rw [mul_comm (h^m * a^m),mul_div_assoc (Real.exp u ^ m), ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hm hu])) (by positivity)
  · simp

theorem edge_tilt (g : Sample n) {Γ β h u : ℝ} (hΓ : 0 ≤ Γ) (hb : 0 ≤ β)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (x y : Cube n) :
    Real.exp (u * count x y) * edge g Γ β h x y ≤ edge g (Γ*Real.exp u) β h x y := by
  unfold edge free count
  rw [mul_left_comm, mul_sum,Real.exp_sum,← prod_mul_distrib,← mul_assoc β]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le
    (pair_nn (mul_nonneg hb hΓ) hh _ _)) (fun i _ => tilt_pair (mul_nonneg hb hΓ) hh hu _ _)

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}

theorem triangular (x y z : Cube n) : count x z ≤ count x y + count y z := by
  unfold count
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases h : x i <;> cases j : y i <;> cases k : z i <;> norm_num [diff]

theorem link_tilt (g : Sample n) {Γ β h u : ℝ} (hΓ : 0 ≤ Γ) (hb : 0 ≤ β)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (k : ℕ) (x y : Cube n) :
    Real.exp (u * count x y) * link (edge g Γ β h) k x y ≤
      link (edge g (Γ*Real.exp u) β h) k x y := by
  induction k generalizing x with
  | zero =>
    by_cases e : x = y <;> simp [link, walk,e,count,diff]
  | succ k ih =>
    rw [link_succ,link_succ,mul_sum]
    apply sum_le_sum
    intro z _
    have a := edge_nn g hΓ hb hh x z
    have b := link_nn (edge_nn g hΓ hb hh) k z y
    have c := edge_tilt g hΓ hb hh hu x z
    have d := ih z
    have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (triangular x z y) hu)
    refine (mul_le_mul_of_nonneg_right e (mul_nonneg a b)).trans ?_
    rw [mul_add,Real.exp_add,mul_mul_mul_comm]
    exact mul_le_mul c d (mul_nonneg (Real.exp_pos _).le b) ((mul_nonneg (Real.exp_pos _).le a).trans c)

def markedMass (g : Sample n) (Γ β t u : ℝ) (k : ℕ) :=
  ∑ x, ∑ y, kernel g Γ (β-t) k x y * kernel g (Γ*Real.exp u) t k y x

theorem markedMass_bound (g : Sample n) {Γ β t u : ℝ} (hΓ : 0 ≤ Γ)
    (ht : 0 ≤ t) (hl : t ≤ β) (hu : 0 ≤ u) (k : ℕ) :
    (∑ p : Cube n × Cube n, prob g Γ β t k p * Real.exp (u * count p.2 p.1)) ≤
      markedMass g Γ β t u k / mass g Γ β t k := by
  unfold prob loop markedMass
  rw [Fintype.sum_prod_type,sum_div]
  apply sum_le_sum
  intro x _
  rw [sum_div]
  apply sum_le_sum
  intro y _
  rw [div_mul_eq_mul_div,mul_assoc, mul_comm (kernel g Γ t k y x)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (link_tilt g hΓ ht (by positivity) hu k y x)
      (link_nn (edge_nn g hΓ (sub_nonneg.mpr hl) (by positivity)) _ _ _))
    (mass_pos g hΓ ht hl k).le

theorem markedMass_trace (g : Sample n) (Γ β t u : ℝ) (k : ℕ) :
    Matrix.trace (slices g Γ (β-t) k * slices g (Γ*Real.exp u) t k) =
      (markedMass g Γ β t u k : ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,slices,path_sum,markedMass,
    kernel,Complex.ofReal_sum,Complex.ofReal_mul]

theorem mgf_limit (g : Sample n) (Γ β t u : ℝ) :
    Tendsto (fun k => markedMass g Γ β t u k / mass g Γ β t k) atTop
      (𝓝 ((Matrix.trace (energyExp (ham (energy g) Γ) (-((β-t:ℝ):ℂ)) *
          energyExp (ham (energy g) (Γ * Real.exp u)) (-(t:ℂ)))).re /
            partition (basis (energy g) Γ) β)) := by
  have e := trace_limit ((trotter g Γ (β-t)).mul (trotter g (Γ*Real.exp u) t))
  simp only [markedMass_trace] at e
  exact ((Complex.continuous_re.tendsto _).comp e).div (trace_partition g Γ β t)
    (partition_pos _ _).ne'

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}

def exceptional (n : ℕ) (r : ℝ) :=
  univ.filter (fun p : Cube n × Cube n => n*r < count p.2 p.1)

theorem mesh_chernoff (g : Sample n) {Γ β t u : ℝ} (hΓ : 0 ≤ Γ)
    (ht : 0 ≤ t) (hl : t ≤ β) (hu : 0 ≤ u) (k : ℕ) (r : ℝ) :
    (∑ p ∈ exceptional n r, prob g Γ β t k p) * Real.exp (u*(n*r)) ≤
      markedMass g Γ β t u k / mass g Γ β t k := by
  have a := (probability g hΓ ht hl k).1
  rw [sum_mul]
  apply le_trans _ (markedMass_bound g hΓ ht hl hu k)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (exceptional n r))
    (fun p _ _ => mul_nonneg (a p) (Real.exp_pos _).le))
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (mem_filter.mp hp).2.le hu)) (a p)

theorem pick_rate {b δ : ℝ} (h : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ b*(Real.exp u - 1) < u*(b+δ) := by
  have q := hasDerivAt_iff_tendsto_slope_zero.mp ((Real.hasDerivAt_exp 0).const_mul b)
  simp only [zero_add,Real.exp_zero,mul_one,smul_eq_mul] at q
  have z := (q.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds (show b < b+δ by linarith))
  obtain ⟨u,hu,hq⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and z).exists
  refine ⟨u,hu,?_⟩
  rw [mul_sub,mul_one]
  exact (inv_mul_lt_iff₀ hu).mp hq

theorem microscopic_activity {Γ β t δ : ℝ} (hΓ : 0 ≤ Γ) (hb : 0 < β) (ht : 0 ≤ t)
    (hl : t ≤ β) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ g : Sample n, ∀ᶠ k : ℕ in atTop,
      (∑ p ∈ exceptional n (Γ*t+δ), prob g Γ β t k p) ≤ 2 * Real.exp (-(n*c)) := by
  obtain ⟨u,hu,hc⟩ := pick_rate (b := Γ*t) hd
  let c := u*(Γ*t+δ) - Γ*t*(Real.exp u-1)
  refine ⟨c,sub_pos.mpr hc,?_⟩
  intro n g
  have h := activity (energy g) hΓ hb ht hl hu.le
  have z := (mgf_limit g Γ β t u).eventually
    (gt_mem_nhds (lt_of_le_of_lt h (show Real.exp _ < 2*Real.exp (n*Γ*t*(Real.exp u-1))
      by linarith [Real.exp_pos (n*Γ*t*(Real.exp u-1))])))
  filter_upwards [z] with k hk
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(n*(Γ*t+δ))))
  rw [mul_assoc,← Real.exp_add,show -(n*c)+u*(n*(Γ*t+δ))=n*Γ*t*(Real.exp u-1) by
    unfold c; ring]
  exact (mesh_chernoff g hΓ ht hl hu.le k _).trans (le_of_lt hk)

end SK
end
end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ}
theorem count_identity (hn : 0 < n) (x y : Cube n) :
    count y x = n*((1-overlap x y)/2) := by
  have e : 2*count y x + (∑ i, s x i * s y i) = (n:ℝ) := by
    unfold count
    rw [mul_sum,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, (1:ℝ) := by
        apply sum_congr rfl
        intro i _
        cases h : x i <;> cases k : y i <;> norm_num [s,diff,h,k]
      _ = _ := by simp
  have h : 0 < (n:ℝ) := by positivity
  unfold overlap
  field_simp
  linarith

theorem mean_count (hn : 0 < n) (g : Sample n) {Γ β t : ℝ} (hΓ : 0 ≤ Γ)
    (ht : 0 ≤ t) (hl : t ≤ β) (k : ℕ) :
    (∑ p, prob g Γ β t k p * count p.2 p.1) =
      n*((1-(mesh Γ β t k g).re)/2) := by
  have v := (probability g hΓ ht hl k).2
  simp only [count_identity hn,mesh,Complex.ofReal_re]
  rw [← v,← sum_sub_distrib,sum_div,mul_sum]
  exact sum_congr rfl fun p _ => by rw [v];ring

theorem lag_control (hn : 0 < n) (g : Sample n) {Γ β t : ℝ} (hΓ : 0 < Γ)
    (hb : 0 < β) (ht : 0 ≤ t) (hl : t ≤ β) :
    1 - (lag Γ β t g).re ≤ 2*Γ*t := by
  have z (u : ℝ) (hu : 0 < u) :
      u * (n*((1-(lag Γ β t g).re)/2)) ≤ n*Γ*t*(Real.exp u-1) := by
    have h0 : Tendsto (fun k => mesh Γ β t k g) atTop (𝓝 (lag Γ β t g)) :=
      loop_to_spectrum hn g hΓ β t
    have h := (Complex.continuous_re.tendsto _).comp h0
    apply Real.exp_le_exp.mp
    apply le_trans _ (activity (energy g) hΓ.le hb ht hl hu.le)
    apply le_of_tendsto_of_tendsto'
      ((((h.const_sub 1).div_const 2).const_mul (n:ℝ)).const_mul u).rexp (mgf_limit g Γ β t u)
    intro k
    change Real.exp (u * (n*((1-(mesh Γ β t k g).re)/2))) ≤ _
    rw [← mean_count hn g hΓ.le ht hl]
    obtain ⟨a,b⟩ := probability g hΓ.le ht hl k
    apply le_trans _ (markedMass_bound g hΓ.le ht hl hu.le k)
    apply exp_average _ (fun p => u*count p.2 p.1) a b
    simp_rw [mul_left_comm (prob g Γ β t k _) u,← mul_sum]
    exact le_rfl
  by_contra! e
  let δ := (1-(lag Γ β t g).re)/2 - Γ*t
  have d : 0 < δ := by unfold δ;linarith
  obtain ⟨u,hu,h⟩ := pick_rate (b := Γ*t) d
  unfold δ at h
  linarith [mul_lt_mul_of_pos_left h (by positivity : 0 < (n:ℝ)),z u hu]

end SK
end
end

#check SK.series_pair
#print axioms SK.series_pair
#check SK.tilt_pair
#print axioms SK.tilt_pair
#check SK.edge_tilt
#print axioms SK.edge_tilt
#check SK.triangular
#print axioms SK.triangular
#check SK.link_tilt
#print axioms SK.link_tilt
#check SK.markedMass_bound
#print axioms SK.markedMass_bound
#check SK.markedMass_trace
#print axioms SK.markedMass_trace
#check SK.mgf_limit
#print axioms SK.mgf_limit
#check SK.mesh_chernoff
#print axioms SK.mesh_chernoff
#check SK.pick_rate
#print axioms SK.pick_rate
#check SK.microscopic_activity
#print axioms SK.microscopic_activity
#check SK.count_identity
#print axioms SK.count_identity
#check SK.mean_count
#print axioms SK.mean_count
#check SK.lag_control
#print axioms SK.lag_control
