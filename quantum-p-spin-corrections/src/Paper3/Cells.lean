module

public import Paper3.Sectors
@[expose] public section

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Paper3
variable {n p : ℕ}

def strand (k : ℕ) (b : Bool) := {ω : Loop | ω.2.1 = k ∧ ω.1 = b}
theorem strand_meas (k : ℕ) (b : Bool) : MeasurableSet (strand k b) :=
  (measurableSet_eq_fun measurable_snd.fst measurable_const).inter
    (measurableSet_eq_fun measurable_fst measurable_const)

def weight (Γ : ℝ) (k : ℕ) : ℝ := Γ^(2*k) / (Nat.factorial (2*k):ℝ) / 2

theorem strand_restrict (L Γ : ℝ) (k : ℕ) (b : Bool) :
    (bare L Γ).restrict (strand k b) = ENNReal.ofReal (weight Γ k) •
       (cube L k).map (encode k b) := by
  ext s hs
  rw [Measure.restrict_apply hs]
  unfold bare
  rw [Measure.sum_apply _ (hs.inter (strand_meas k b)),tsum_eq_single k]
  · rw [Measure.smul_apply,Measure.add_apply,
      Measure.map_apply (encode_meas _ _) (hs.inter (strand_meas k b)),
      Measure.map_apply (encode_meas _ _) (hs.inter (strand_meas k b)),
      Measure.smul_apply,Measure.map_apply (encode_meas _ _) hs]
    cases b <;> simp [Set.preimage,strand,encode,weight]
  · intro j hj
    rw [Measure.smul_apply,Measure.add_apply,
      Measure.map_apply (encode_meas _ _) (hs.inter (strand_meas k b)),
      Measure.map_apply (encode_meas _ _) (hs.inter (strand_meas k b))]
    simp [Set.preimage,strand,encode,hj]

abbrev Profile (n : ℕ) := Fin n → ℕ
abbrev Locations (q : Profile n) := (i : Fin n) → Fin (2*q i) → ℝ
def cell (x : Spin n) (q : Profile n) := Set.univ.pi fun i => strand (q i) (x i)
def pack (x : Spin n) (q : Profile n) (u : Locations q) : Fin n → Loop :=
  fun i => encode (q i) (x i) (u i)
def boxes (L : ℝ) (q : Profile n) : Measure (Locations q) :=
  Measure.pi fun i => cube L (q i)

theorem cell_meas (x : Spin n) (q : Profile n) : MeasurableSet (cell x q) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => strand_meas _ _

theorem pack_meas (x : Spin n) (q : Profile n) : Measurable (pack x q) :=
  measurable_pi_lambda _ fun i => (encode_meas _ _).comp (measurable_pi_apply i)

instance cube_finite (L : ℝ) (k : ℕ) : IsFiniteMeasure (cube L k) := by
  unfold cube; infer_instance

theorem cell_restrict (x : Spin n) (q : Profile n) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    (bareN n L Γ).restrict (cell x q) =
    (∏ i, ENNReal.ofReal (weight Γ (q i))) • (boxes L q).map (pack x q) := by
  have : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  unfold bareN cell
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (pack_meas x q) (MeasurableSet.univ_pi hs)]
  have hpre : pack x q ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => encode (q i) (x i) ⁻¹' s i) := by
    ext u; simp [pack]
  rw [hpre]
  unfold boxes
  rw [Measure.pi_pi,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [strand_restrict,Measure.smul_apply,smul_eq_mul,Measure.map_apply (encode_meas _ _) (hs i)]

def rewardBox (L : ℝ) (g : Couplings n p) (x : Spin n) (q : Profile n) : ℝ :=
  ∫ u, Real.exp (action L g (pack x q u)) ∂boxes L q
def symmetryFactor (q : Profile n) := ∏ i, (Nat.factorial (2*q i) : ℝ)

theorem cell_integral (g : Couplings n p) (x : Spin n) (q : Profile n)
    {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    (∫ ω in cell x q, Real.exp (action L g ω) ∂bareN n L Γ) =
      Γ^(2 * ∑ i, q i) / (2:ℝ)^n * (rewardBox L g x q / symmetryFactor q) := by
  rw [cell_restrict x q hL hΓ,integral_smul_measure,ENNReal.toReal_prod,
    integral_map (pack_meas _ _).aemeasurable (measurable_action g L).exp.aestronglyMeasurable]
  have hh i : (ENNReal.ofReal (weight Γ (q i))).toReal = weight Γ (q i) :=
    ENNReal.toReal_ofReal (by unfold weight; positivity)
  simp only [hh,smul_eq_mul]
  simp only [weight,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,← mul_sum]
  unfold rewardBox symmetryFactor
  ring

def profiles (n k : ℕ) : Finset (Profile n) :=
  (Fintype.piFinset fun _ => range (k+1)).filter (fun q => 2 * ∑ i, q i = k)

theorem mem_profiles {k : ℕ} {q : Profile n} : q ∈ profiles n k ↔ 2 * ∑ i, q i = k := by
  rw [profiles,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range]
  have hle : q i ≤ ∑ j, q j := single_le_sum (fun j _ => Nat.zero_le (q j)) (mem_univ i)
  omega

def category (a : Spin n × Profile n) := cell a.1 a.2

theorem sector_cells (n k : ℕ) : sector n k =
    ⋃ a ∈ (univ : Finset (Spin n)) ×ˢ profiles n k, category a := by
  ext ω
  simp only [sector,Set.mem_ofPred_eq,jumps,Set.mem_iUnion,mem_product,mem_univ,
    true_and,mem_profiles,category,cell,Set.mem_univ_pi,strand,Prod.exists]
  constructor
  · intro h
    exact ⟨fun i => (ω i).1,fun i => (ω i).2.1,h,fun _ => ⟨rfl,rfl⟩⟩
  · rintro ⟨x,q,hq,hω⟩
    simp_rw [fun i => (hω i).1]
    exact hq

theorem category_disjoint : Pairwise (Function.onFun Disjoint (@category n)) := by
  rintro ⟨x,q⟩ ⟨y,r⟩ hne
  apply Set.disjoint_left.mpr
  intro ω hx hy
  apply hne
  have hh i : (ω i).2.1 = q i ∧ (ω i).1 = x i := Set.mem_univ_pi.mp hx i
  have hk i : (ω i).2.1 = r i ∧ (ω i).1 = y i := Set.mem_univ_pi.mp hy i
  exact Prod.ext (funext fun i => (hh i).2.symm.trans (hk i).2)
    (funext fun i => (hh i).1.symm.trans (hk i).1)

def boxSum (L : ℝ) (g : Couplings n p) (x : Spin n) (k : ℕ) :=
  ∑ q ∈ profiles n k, rewardBox L g x q / symmetryFactor q

theorem product_coefficient (g : Couplings n p) (k : ℕ) {L Γ : ℝ}
    (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    productTerm L Γ g k = Γ^k / (2:ℝ)^n * ∑ x, boxSum L g x k := by
  unfold productTerm
  rw [sector_cells,integral_biUnion_finset _ (fun a _ => cell_meas a.1 a.2)
    (fun _ _ _ _ h => category_disjoint h)
    (fun _ _ => (reward_integrable g hL hΓ).integrableOn),sum_product,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [boxSum,mul_sum]
  apply sum_congr rfl
  intro q hq
  exact (cell_integral g x q hL hΓ).trans (by rw [mem_profiles.mp hq])
end Paper3
