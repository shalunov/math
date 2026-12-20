module
public import SKJPanels

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKJSchur


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {K : JMat}

def jStep (K : JMat) (h : ℕ) : JMat :=
  fun i j => K i j - K i h*K j h/(1+K h h)

def jRest (K : JMat) : ℕ → JMat
  := Nat.rec K (fun n L => jStep L (2*n))

theorem j_succ (K : JMat) (n : ℕ) : jRest K (n+1) = jStep (jRest K n) (2*n) := rfl

def jCoef (K : JMat) (i n : ℕ) :=
  jRest K n i (2*n)/Real.sqrt (1+jRest K n (2*n) (2*n))

theorem j_diag (s : JPos K) (i : ℕ) : 0 ≤ K i i := by
  simpa using s.2 1 (fun _ => i) (fun _ => 1)

theorem j_extend (s : JPos K) (h : ℕ) (r : Fin d → ℕ) (b : Fin d → ℝ) (t : ℝ) :
    0 ≤ t^2*K h h + 2*t*(∑ i, b i*K (r i) h) + ∑ i, ∑ j, b i*b j*K (r i) (r j) := by
  have e := s.2 (d+1) (Fin.cons h r) (Fin.cons t b)
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib] at e
  rw [show (∑ j, t*b j*K h (r j)) = t*(∑ j, b j*K (r j) h) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [s.1 h]; ring,
    show (∑ j, b j*t*K (r j) h) = t*(∑ j, b j*K (r j) h) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring] at e
  linarith only [e]

theorem j_step (s : JPos K) (h : ℕ) : JPos (jStep K h) := by
  refine ⟨fun i j => by unfold jStep; rw [s.1 i j,mul_comm (K i h)],fun d r b => ?_⟩
  let y := ∑ i, b i*K (r i) h
  let t := -y/(1+K h h)
  have hp : 0 < 1 + K h h := by linarith [j_diag s h]
  have e := add_nonneg (j_extend s h r b t) (sq_nonneg t)
  have z : t^2*K h h + 2*t*y + t^2 = -y^2/(1+K h h) := by
    unfold t; field_simp; ring
  have w : ∑ i, ∑ j, b i*b j*(K (r i) h*K (r j) h/(1+K h h)) = y^2/(1+K h h) := by
    unfold y
    rw [sq,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [jStep,mul_sub,Finset.sum_sub_distrib,w]
  unfold y at z ⊢
  rw [neg_div] at z
  linarith only [e,z]

theorem j_rest (s : JPos K) (n : ℕ) : JPos (jRest K n) := by
  induction n with
  | zero => exact s
  | succ n e => exact j_step e _

theorem j_decomp (s : JPos K) (n i j : ℕ) :
    ∑ k ∈ Finset.range n, jCoef K i k*jCoef K j k = K i j - jRest K n i j := by
  induction n with
  | zero => simp [jRest]
  | succ n e =>
    rw [Finset.sum_range_succ,e]
    unfold jCoef
    rw [div_mul_div_comm,Real.mul_self_sqrt (add_nonneg zero_le_one (j_diag (j_rest s n) _)),j_succ]
    unfold jStep
    ring

theorem j_energy (s : JPos K) (c : ∀ i, K i i ≤ 1) (i n : ℕ) :
    (∑ k ∈ Finset.range n, (jCoef K i k)^2) ≤ 1 ∧ jRest K n i i ≤ 1 := by
  simp only [sq]
  have l : 0 ≤ ∑ k ∈ Finset.range n, jCoef K i k*jCoef K i k :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  rw [j_decomp s] at l ⊢
  constructor <;> linarith [j_diag (j_rest s n) i,c i]

theorem j_covariant (K : JMat) (r : ℕ → ℕ) (n : ℕ)
    (e : ∀ k < n, r (2*k) = 2*k) (i j : ℕ) :
    jRest (fun i j => K (r i) (r j)) n i j = jRest K n (r i) (r j) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n z =>
    simp only [j_succ,jStep,z (fun k h => e k (by omega)),e n (by omega)]

theorem j_rest_meas (hb : 0 < β) (n i j : ℕ) :
    Measurable fun A => jRest (jCoord hb A) n i j := by
  induction n generalizing i j with
  | zero => exact (continuous_const.inner (continuous_apply (i,j))).measurable
  | succ n z =>
    simp only [j_succ,jStep]
    exact (z _ _).sub (((z _ _).mul (z _ _)).div (measurable_const.add (z _ _)))
end SKJSchur

section SKJSwap


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {τ : ProbabilityMeasure FullBlocks}

def jLoss (hb : 0 < β) (i j n : ℕ) (A : FullBlocks) :=
  min 1 ((jRest (jCoord hb A) n i j)^2)

theorem j_loss_tame (hb : 0 < β) (i j n : ℕ) : Tame (jLoss hb i j n) := by
  refine ⟨measurable_const.min ((j_rest_meas hb n i j).pow_const _),1,fun A => ?_⟩
  unfold jLoss
  rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact min_le_left _ _

theorem j_exchange (hb : 0 < β) (u : realizesPanels τ Λ) (i j n : ℕ) (h : i ≠ j) :
    (∫ A, jLoss hb (2*i+1) (2*j+1) n A ∂τ.toMeasure) =
    ∫ A, jLoss hb (2*i+1) (2*n) n A ∂τ.toMeasure := by
  let r := (Equiv.swap (2*j+1) (2*n)).toEmbedding
  have w := array_preserving u r
  conv_lhs => rw [← w.map_eq,integral_map w.measurable.aemeasurable
    (j_loss_tame hb (2*i+1) (2*j+1) n).1.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with A
  have f (k : ℕ) (e : k < n) : r (2*k) = 2*k :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have g : r (2*i+1) = 2*i+1 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have l : r (2*j+1) = 2*n := Equiv.swap_apply_left _ _
  unfold jLoss
  exact congrArg (fun t : ℝ => min 1 (t^2)) ((j_covariant (jCoord hb A) r n f (2*i+1)
    (2*j+1)).trans (by rw [g,l]))

theorem j_error_sum (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (i N : ℕ) :
    ∑ n ∈ Finset.range N, (∫ A, jLoss hb i (2*n) n A ∂τ.toMeasure) ≤ 2 := by
  rw [← integral_finsetSum _ (fun n _ => tame_int (j_loss_tame hb i (2*n) n))]
  have H := integrable_finsetSum (μ:=τ.toMeasure) (Finset.range N)
    (fun n _ => tame_int (j_loss_tame hb i (2*n) n))
  refine (integral_mono_ae H (integrable_const (2:ℝ)) ?_).trans (by simp)
  filter_upwards [Measure.support_mem_ae] with A z
  obtain ⟨s,c⟩ := j_positive a p u z
  refine le_trans ?_ (show 2*(∑ n ∈ Finset.range N, jCoef (jCoord hb A) i n ^ 2) ≤ 2 by
    linarith [(j_energy s c i N).1])
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  refine (min_le_right _ _).trans ?_
  unfold jCoef
  have h := j_diag (j_rest s n) (2*n)
  have e := (j_energy s c (2*n) n).2
  rw [div_pow,Real.sq_sqrt (by linarith),← mul_div_assoc,le_div_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_left (by linarith : 1+jRest (jCoord hb A) n (2*n) (2*n) ≤ 2)
    (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem j_vanish (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (i j : ℕ) (h : i ≠ j) :
    ∀ᵐ A ∂τ.toMeasure, Tendsto (fun n => jRest (jCoord hb A) n (2*i+1) (2*j+1)) atTop (𝓝 0) := by
  have m (n : ℕ) (A : FullBlocks) : 0 ≤ jLoss hb (2*i+1) (2*j+1) n A :=
    le_min zero_le_one (sq_nonneg _)
  have w : Summable fun n => ∫ A, jLoss hb (2*i+1) (2*j+1) n A ∂τ.toMeasure := by
    apply summable_of_sum_range_le (fun n => integral_nonneg (m n)) (c:=2)
    intro N
    simp_rw [j_exchange hb u i j _ h]
    exact j_error_sum a p u _ N
  filter_upwards [summable_hits (fun n => j_loss_tame hb (2*i+1) (2*j+1) n) m w] with A z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have l := z.sqrt
  rw [Real.sqrt_zero] at l
  refine l.congr' ?_
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with n e
  unfold jLoss at e ⊢
  rw [min_eq_right (by exact ((min_lt_iff.mp e).resolve_left (lt_irrefl _)).le),Real.sqrt_sq_eq_abs]
end SKJSwap

section SKJEmbed


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
def jArc (n : ℕ) : Set ℝ := Set.Ioc ((1/2:ℝ)^(n+1)) ((1/2:ℝ)^n)
def jTile (n : ℕ) := jArc n ×ˢ (Set.univ : Set ℝ)

theorem j_tile_meas (n : ℕ) : MeasurableSet (jTile n) := measurableSet_Ioc.prod MeasurableSet.univ

theorem j_tile_pos (n : ℕ) : 0 < clock2.real (jTile n) := by
  have h : jArc n ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have w : (1/2:ℝ)^(n+1) < (1/2:ℝ)^n :=
    by rw [pow_succ]; exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  rw [Measure.real,jTile,Measure.prod_prod,measure_univ,mul_one,clock,
    Measure.restrict_apply (show MeasurableSet (jArc n) from measurableSet_Ioc),Set.inter_eq_self_of_subset_left h,jArc,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_pos.mpr w).le]
  exact sub_pos.mpr w

theorem j_tile_sep {i j : ℕ} (h : i < j) : jTile i ∩ jTile j = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x g
  exact (not_lt_of_ge (g.2.1.2.trans (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show i+1 ≤ j from h)))) g.1.1.1

def jBasis (i : ℕ) : Kern := (Real.sqrt (clock2.real (jTile i)))⁻¹ •
  indicatorConstLp 2 (j_tile_meas i) (measure_ne_top clock2 _) (1:ℝ)

theorem j_basis : Orthonormal ℝ jBasis := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold jBasis
  rw [real_inner_smul_left,real_inner_smul_right,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
  split
  next h =>
    subst j
    rw [Set.inter_self,← mul_assoc,← mul_inv,Real.mul_self_sqrt (j_tile_pos i).le,
      inv_mul_cancel₀ (j_tile_pos i).ne']
  next h =>
    have g : jTile i ∩ jTile j = ∅ :=
      (lt_or_gt_of_ne h).elim j_tile_sep (fun k => (Set.inter_comm ..).trans (j_tile_sep k))
    simp [g]

theorem j_summable {c : ℕ → ℝ} (s : Summable fun n => c n ^ 2) :
    Summable fun n => c n • jBasis n := by
  rw [summable_iff_cauchySeq_finset,cauchySeq_finset_iff_sum_vanishing] at s ⊢
  intro U h
  obtain ⟨ε,e,r⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨t,g⟩ := s _ (gt_mem_nhds (pow_pos e 2))
  refine ⟨t,fun w a => r ?_⟩
  rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) e.le,← real_inner_self_eq_norm_sq,
    j_basis.inner_sum c c w]
  simpa [sq] using g w a

def jVec (hb : 0 < β) (A : FullBlocks) (i : ℕ) : Kern :=
  ∑' n, jCoef (jCoord hb A) (2*i+1) n • jBasis n

theorem j_vec_meas (hb : 0 < β) (i : ℕ) : Measurable fun A => jVec hb A i := by
  apply Measurable.tsum
  intro n
  exact ((j_rest_meas hb n _ _).div (measurable_const.add
    (j_rest_meas hb n _ _)).sqrt).smul measurable_const

theorem j_vec_limit {A : FullBlocks} (h : JPos (jCoord hb A) ∧ ∀ i, jCoord hb A i i ≤ 1)
    (i : ℕ) : Tendsto (fun N => ∑ n ∈ Finset.range N, jCoef (jCoord hb A) (2*i+1) n • jBasis n)
      atTop (𝓝 (jVec hb A i)) :=
  (j_summable (summable_of_sum_range_le (fun _ => sq_nonneg _) (fun N =>
    (j_energy h.1 h.2 (2*i+1) N).1))).hasSum.tendsto_sum_nat

theorem j_vec_bound {A : FullBlocks} (h : JPos (jCoord hb A) ∧ ∀ i, jCoord hb A i i ≤ 1)
    (i : ℕ) : ‖jVec hb A i‖ ≤ 1 := by
  have w := j_vec_limit h i
  have l : inner ℝ (jVec hb A i) (jVec hb A i) ≤ 1 := by
    apply le_of_tendsto (w.inner w)
    filter_upwards with N
    rw [j_basis.inner_sum]
    simpa [sq] using (j_energy h.1 h.2 (2*i+1) N).1
  rw [real_inner_self_eq_norm_sq] at l
  nlinarith

theorem j_vec_inner {A : FullBlocks} (h : JPos (jCoord hb A) ∧ ∀ i, jCoord hb A i i ≤ 1)
    (i j : ℕ) (e : Tendsto (fun n => jRest (jCoord hb A) n (2*i+1) (2*j+1)) atTop (𝓝 0)) :
    inner ℝ (jVec hb A i) (jVec hb A j) = jCoord hb A (2*i+1) (2*j+1) := by
  have l := (j_vec_limit h i).inner (𝕜:=ℝ) (j_vec_limit h j)
  have w := (tendsto_const_nhds (x:=jCoord hb A (2*i+1) (2*j+1))).sub e
  rw [sub_zero] at w
  apply tendsto_nhds_unique l
  refine w.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [j_basis.inner_sum]
  simpa using (j_decomp h.1 n (2*i+1) (2*j+1)).symm
end SKJEmbed

section SKJOdd


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
variable {τ : ProbabilityMeasure FullBlocks}

def jOdds (r : ℕ ↪ ℕ) (n : ℕ) := if n%2 = 0 then n else 2*r (n/2)+1

theorem j_evens (r : ℕ ↪ ℕ) (n : ℕ) : jOdds r (2*n) = 2*n := by
  unfold jOdds
  rw [if_pos (by omega)]

theorem j_odds (r : ℕ ↪ ℕ) (n : ℕ) : jOdds r (2*n+1) = 2*r n+1 := by
  unfold jOdds
  rw [if_neg (by omega),show (2*n+1)/2 = n by omega]

theorem j_inj (r : ℕ ↪ ℕ) : Function.Injective (jOdds r) := by
  intro i j h
  unfold jOdds at h
  split_ifs at h <;> try omega
  have := r.injective (show r (i/2)=r (j/2) by omega)
  omega

def jZ (hb : 0 < β) (A : FullBlocks) : GramSample :=
  fun i => (jVec hb A i,A (2*i+1,2*i+1))

theorem j_z_meas (hb : 0 < β) : Measurable (jZ hb) :=
  measurable_pi_lambda _ fun i => (j_vec_meas hb i).prodMk (measurable_pi_apply _)

def jShift (r : ℕ ↪ ℕ) (z : GramSample) : GramSample := z ∘ r

theorem j_equiv (hb : 0 < β) (r : ℕ ↪ ℕ) :
    jShift r ∘ jZ hb = jZ hb ∘ shiftBlocks ⟨jOdds r,j_inj r⟩ := by
  funext A i
  change (jVec hb A (r i), A _) = (jVec hb (shiftBlocks _ A) i,A (jOdds r _,jOdds r _))
  rw [j_odds]
  congr 1
  unfold jVec
  apply tsum_congr
  intro n
  have e := j_covariant (jCoord hb A) (jOdds r) n (fun k _ => j_evens r k)
  change _ = (jRest (fun i j => jCoord hb A (jOdds r i) (jOdds r j)) n (2*i+1) (2*n) /
    Real.sqrt (1+jRest (fun i j => jCoord hb A (jOdds r i) (jOdds r j)) n (2*n) (2*n))) • jBasis n
  rw [e,e,j_evens,j_odds]
  rfl

def jLaw (hb : 0 < β) (τ : ProbabilityMeasure FullBlocks) :=
  τ.map (j_z_meas hb).aemeasurable

def JInvariant (σ : ProbabilityMeasure GramSample) :=
  ∀ r : ℕ ↪ ℕ, MeasurePreserving (jShift r) σ.toMeasure σ.toMeasure

theorem j_invariant (hb : 0 < β) (u : realizesPanels τ Λ) : JInvariant (jLaw hb τ) := by
  intro r
  have m : Measurable (jShift r) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have w := array_preserving u ⟨jOdds r,j_inj r⟩
  refine ⟨m,?_⟩
  change (τ.toMeasure.map (jZ hb)).map _ = τ.toMeasure.map (jZ hb)
  rw [Measure.map_map m (j_z_meas hb),j_equiv,← Measure.map_map (j_z_meas hb) w.measurable,w.map_eq]

theorem j_blocks (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) :
    ∀ᵐ A ∂τ.toMeasure, ∀ i j, gramBlocks hb (jZ hb A) (i,j) = A (2*i+1,2*j+1) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases h : i = j
  · subst j
    exact Eventually.of_forall fun A => by simp [gramBlocks,jZ]
  filter_upwards [Measure.support_mem_ae,j_vanish a p u i j h] with A z l
  simp only [gramBlocks,jZ,if_neg h,j_vec_inner (j_positive a p u z) i j l]
  exact (j_static a p u z (show 2*i+1 ≠ 2*j+1 by omega)).symm

def jHead (d : ℕ) (z : GramSample) : Fin d → GramPoint := fun i => z i

theorem j_head_meas (d : ℕ) : Measurable (jHead d) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem j_gram_cont (hb : 0 < β) : Continuous (gramPanel (d:=d) hb) := by
  apply continuous_pi
  intro i
  unfold gramPanel
  split <;> fun_prop

theorem j_panels (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (u : realizesPanels τ Λ) (d : ℕ) :
    ((jLaw hb τ).toMeasure.map (jHead d)).map (gramPanel hb) = (Λ d).toMeasure := by
  let r : Fin d ↪ ℕ := ⟨fun i => 2*i.val+1,fun i j h => Fin.ext (by dsimp at h; omega)⟩
  change ((τ.toMeasure.map (jZ hb)).map _).map _ = _
  rw [Measure.map_map (j_head_meas _) (j_z_meas hb),
    Measure.map_map (j_gram_cont hb).measurable ((j_head_meas _).comp (j_z_meas hb)),← u r]
  apply Measure.map_congr
  filter_upwards [j_blocks a p u] with A w
  funext t
  have v := w t.1.val t.2.val
  simp only [gramBlocks,Fin.val_inj] at v
  exact v
end SKJOdd

-- REPORTS
end SK
end
end
#check SK.j_succ
#print axioms SK.j_succ
#check SK.j_diag
#print axioms SK.j_diag
#check SK.j_extend
#print axioms SK.j_extend
#check SK.j_step
#print axioms SK.j_step
#check SK.j_rest
#print axioms SK.j_rest
#check SK.j_decomp
#print axioms SK.j_decomp
#check SK.j_energy
#print axioms SK.j_energy
#check SK.j_covariant
#print axioms SK.j_covariant
#check SK.j_rest_meas
#print axioms SK.j_rest_meas
#check SK.j_loss_tame
#print axioms SK.j_loss_tame
#check SK.j_exchange
#print axioms SK.j_exchange
#check SK.j_error_sum
#print axioms SK.j_error_sum
#check SK.j_vanish
#print axioms SK.j_vanish
#check SK.j_tile_meas
#print axioms SK.j_tile_meas
#check SK.j_tile_pos
#print axioms SK.j_tile_pos
#check SK.j_tile_sep
#print axioms SK.j_tile_sep
#check SK.j_basis
#print axioms SK.j_basis
#check SK.j_summable
#print axioms SK.j_summable
#check SK.j_vec_meas
#print axioms SK.j_vec_meas
#check SK.j_vec_limit
#print axioms SK.j_vec_limit
#check SK.j_vec_bound
#print axioms SK.j_vec_bound
#check SK.j_vec_inner
#print axioms SK.j_vec_inner
#check SK.j_evens
#print axioms SK.j_evens
#check SK.j_odds
#print axioms SK.j_odds
#check SK.j_inj
#print axioms SK.j_inj
#check SK.j_z_meas
#print axioms SK.j_z_meas
#check SK.j_equiv
#print axioms SK.j_equiv
#check SK.j_invariant
#print axioms SK.j_invariant
#check SK.j_blocks
#print axioms SK.j_blocks
#check SK.j_head_meas
#print axioms SK.j_head_meas
#check SK.j_gram_cont
#print axioms SK.j_gram_cont
#check SK.j_panels
#print axioms SK.j_panels
