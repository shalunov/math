module

public import Paper3.PotentialFlow
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter Topology
namespace Paper3.Cut
variable {n : ℕ}
open scoped ENNReal
def actionV (L : ℝ) (g : Spin n → ℝ) (ω : Fin n → Loop) :=
  ∫ t in Set.Icc (0:ℝ) L, g (state ω t)
def productTraceV (L Γ : ℝ) (g : Spin n → ℝ) :=
  ∫ ω, Real.exp (actionV L g ω) ∂bareN n L Γ

theorem measurable_actionV (g : Spin n → ℝ) (L : ℝ) : Measurable (actionV L g) := by
  have h := ((measurable_of_countable g).comp measurable_state).stronglyMeasurable
  exact (h.integral_prod_right' (ν:=volume.restrict (Set.Icc (0:ℝ) L))).measurable

theorem action_boundV (g : Spin n → ℝ) (ω : Fin n → Loop) {L : ℝ} (hL : 0 ≤ L) :
    ‖actionV L g ω‖ ≤ ‖g‖ * L := by
  have h := norm_integral_le_of_norm_le_const
    (μ:=volume.restrict (Set.Icc (0:ℝ) L)) (f:=fun t => g (state ω t))
    (Filter.Eventually.of_forall fun t => norm_le_pi_norm g (state ω t))
  simpa [actionV,Measure.real,Real.volume_Icc,hL] using h

theorem reward_integrableV (g : Spin n → ℝ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Integrable (fun ω => Real.exp (actionV L g ω)) (bareN n L Γ) := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.of_bound (measurable_actionV g L).exp.aestronglyMeasurable (Real.exp (‖g‖*L))
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans (action_boundV g ω hL)

theorem action_visitsV (L : ℝ) (g : Spin n → ℝ) (ω : Fin n → Loop) :
    actionV L g ω = ∑ x, occupation L ω x * g x := by
  unfold actionV occupation
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => (occupation_integrable L ω x).mul_const (g x))]
  simp [ite_mul]

def productTermV (L Γ : ℝ) (g : Spin n → ℝ) (k : ℕ) :=
  ∫ ω in sector n k, Real.exp (actionV L g ω) ∂bareN n L Γ
def orderedTermV (L Γ : ℝ) (g : Spin n → ℝ) (k : ℕ) :=
  (∑ x : Spin n, loopTerm g Γ L x x k) / (2:ℝ)^n

theorem product_decompositionV (g : Spin n → ℝ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    HasSum (productTermV L Γ g) (productTraceV L Γ g) := by
  have hd : Pairwise (Function.onFun Disjoint (sector n)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (Eq.trans (show jumps ω = i from hi).symm hj)
  have hu : ⋃ i, sector n i = Set.univ := by
    ext ω; exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr ⟨jumps ω,rfl⟩⟩
  have ha := hasSum_integral_iUnion (measurable_sector n) hd
    (reward_integrableV g hL hΓ).integrableOn
  rw [hu,setIntegral_univ] at ha
  exact ha

def rewardBoxV (L : ℝ) (g : Spin n → ℝ) (x : Spin n) (q : Profile n) : ℝ :=
  ∫ u, Real.exp (actionV L g (pack x q u)) ∂boxes L q

theorem cell_integralV (g : Spin n → ℝ) (x : Spin n) (q : Profile n)
    {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    (∫ ω in cell x q, Real.exp (actionV L g ω) ∂bareN n L Γ) =
      Γ^(2 * ∑ i, q i) / (2:ℝ)^n * (rewardBoxV L g x q / symmetryFactor q) := by
  rw [cell_restrict x q hL hΓ,integral_smul_measure,ENNReal.toReal_prod,
    integral_map (pack_meas _ _).aemeasurable (measurable_actionV g L).exp.aestronglyMeasurable]
  have hh i : (ENNReal.ofReal (weight Γ (q i))).toReal = weight Γ (q i) :=
    ENNReal.toReal_ofReal (by unfold weight; positivity)
  simp only [hh,smul_eq_mul]
  simp only [weight,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,← mul_sum]
  unfold rewardBoxV symmetryFactor
  ring

def boxSumV (L : ℝ) (g : Spin n → ℝ) (x : Spin n) (k : ℕ) :=
  ∑ q ∈ profiles n k, rewardBoxV L g x q / symmetryFactor q

theorem product_coefficientV (g : Spin n → ℝ) (k : ℕ) {L Γ : ℝ}
    (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    productTermV L Γ g k = Γ^k / (2:ℝ)^n * ∑ x, boxSumV L g x k := by
  unfold productTermV
  rw [sector_cells,integral_biUnion_finset _ (fun a _ => cell_meas a.1 a.2)
    (fun _ _ _ _ h => category_disjoint h)
    (fun _ _ => (reward_integrableV g hL hΓ).integrableOn),sum_product,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [boxSumV,mul_sum]
  apply sum_congr rfl
  intro q hq
  exact (cell_integralV g x q hL hΓ).trans (by rw [mem_profiles.mp hq])

def flatRewardV (L : ℝ) (g : Spin n → ℝ) (x : Spin n) (q : Profile n)
    (v : Slots q → ℝ) := Real.exp (actionV L g (pack x q (nest q v)))
theorem flat_meas_expV (L : ℝ) (g : Spin n → ℝ) (x : Spin n) (q : Profile n) :
    Measurable (flatRewardV L g x q) :=
  (measurable_actionV g L).exp.comp ((pack_meas x q).comp (nest_meas q))

theorem flat_integralV (L : ℝ) (g : Spin n → ℝ) (x : Spin n) (q : Profile n) :
    rewardBoxV L g x q = ∫ v, flatRewardV L g x q v ∂Latest.rect (Slots q) L := by
  rw [← flat_law, integral_map (flat_meas q).aemeasurable
    (flat_meas_expV L g x q).aestronglyMeasurable]
  rfl

theorem ordered_coefficientV (g : Spin n → ℝ) (L Γ : ℝ) (k : ℕ) :
    orderedTermV L Γ g k = Γ^k / (2:ℝ)^n * ∑ x, loopTerm g 1 L x x k := by
  unfold orderedTermV
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro x _
  unfold loopTerm
  rw [iter_scale _ Γ]
  ring

open Labels
theorem closed_walkV {k : ℕ} {q : Profile n} (hq : q ∈ profiles n k)
    (x : Spin n) (g : Spin n → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    rewardBoxV L g x q / symmetryFactor q = walk g x k (twice q) x L := by
  have h := marked_walk g x (doubled hq) hL
  have hc : Labels.parity x (twice q) = x := by rw [closed_iff]; simp [twice]
  rw [if_pos hc] at h
  change rewardBoxV L g x q / factorials (twice q) = _
  rw [div_eq_iff (factorials_pos _).ne',mul_comm,← h,flat_integralV]
  unfold Labels.reward
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp only [flatRewardV,work,actionV]
  simp only [times_agree]

theorem diagonalV (g : Spin n → ℝ) (x : Spin n) (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    boxSumV L g x k = loopTerm g 1 L x x k := by
  rw [← counts_kernel]
  let S := (allCounts n k).filter fun d => Labels.parity x d = x
  have hs : ∑ d ∈ S, walk g x k d x L =
      ∑ d ∈ allCounts n k, walk g x k d x L := by
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have h := marked_walk g x hd hL
    have he : Labels.parity x d ≠ x := fun hh => hn (mem_filter.mpr ⟨hd,hh⟩)
    rw [if_neg he] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (factorials_pos d).ne'
  rw [← hs,boxSumV]
  apply sum_bij (fun q _ => twice q)
  · intro q hq
    refine mem_filter.mpr ⟨doubled hq,?_⟩
    rw [closed_iff]; simp [twice]
  · intro q _ r _ he
    funext i
    have ha := congrFun he i
    unfold twice at ha; omega
  · intro d hd
    obtain ⟨hk,he⟩ := mem_filter.mp hd
    rw [closed_iff] at he
    let q : Profile n := fun i => d i / 2
    have hh : twice q = d := by
      funext i; change 2*(d i/2) = d i
      have hi := he i; omega
    refine ⟨q,mem_profiles.mpr ?_,hh⟩
    rw [mul_sum]; exact (congrArg (fun z : Profile n => ∑ i, z i) hh).trans (mem_counts.mp hk)
  · intro q hq; exact closed_walkV hq x g hL


theorem fk (V : Spin n → ℝ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    partition L Γ V = ∫ ω, Real.exp (actionV L V ω) ∂bareN n L Γ := by
  have he : orderedTermV L Γ V = productTermV L Γ V := by
    funext k
    rw [ordered_coefficientV,product_coefficientV V k hL hΓ]
    simp_rw [diagonalV _ _ _ hL]
  have hh : HasSum (orderedTermV L Γ V) (partition L Γ V) := ordered_traceV V hL hΓ
  rw [he] at hh
  exact hh.unique (product_decompositionV V hL hΓ)
end Paper3.Cut
