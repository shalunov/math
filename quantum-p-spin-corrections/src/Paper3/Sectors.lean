module

public import Paper3.Occupation
@[expose] public section

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Paper3
variable {n p : ℕ}

def jumps (ω : Fin n → Loop) := 2 * ∑ i, (ω i).2.1
def sector (n k : ℕ) := {ω : Fin n → Loop | jumps ω = k}
def productTerm (L Γ : ℝ) (g : Couplings n p) (k : ℕ) :=
  ∫ ω in sector n k, Real.exp (action L g ω) ∂bareN n L Γ
def orderedTerm (L Γ : ℝ) (g : Couplings n p) (k : ℕ) :=
  (∑ x : Spin n, loopTerm (U g) Γ L x x k) / (2:ℝ)^n

theorem measurable_sector (n k : ℕ) : MeasurableSet (sector n k) := by
  have h : Measurable (@jumps n) := by
    unfold jumps
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).snd.fst)
  exact measurableSet_eq_fun h measurable_const

theorem product_decomposition (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    HasSum (productTerm L Γ g) (productTrace L Γ g) := by
  have hd : Pairwise (Function.onFun Disjoint (sector n)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (Eq.trans (show jumps ω = i from hi).symm hj)
  have hu : ⋃ i, sector n i = Set.univ := by
    ext ω; exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr ⟨jumps ω,rfl⟩⟩
  have ha := hasSum_integral_iUnion (measurable_sector n) hd
    (reward_integrable g hL hΓ).integrableOn
  rw [hu,setIntegral_univ] at ha
  exact ha

def initialSector (b : Bool) := {ω : Loop | ω.2.1 = 0 ∧ ω.1 = b}

theorem initialSector_meas (b : Bool) : MeasurableSet (initialSector b) :=
  (measurableSet_eq_fun measurable_snd.fst measurable_const).inter
    (measurableSet_eq_fun measurable_fst measurable_const)

theorem initialSector_mass {L : ℝ} (hL : 0 ≤ L) (Γ : ℝ) (b : Bool) :
    bare L Γ (initialSector b) = ENNReal.ofReal (1/2) := by
  unfold bare
  rw [Measure.sum_apply _ (initialSector_meas b),tsum_eq_single 0]
  · rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply (encode_meas _ _) (initialSector_meas b),
      Measure.map_apply (encode_meas _ _) (initialSector_meas b)]
    cases b <;> simp [Set.preimage,initialSector,encode,cube_mass hL]
  · intro k hk
    rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply (encode_meas _ _) (initialSector_meas b),
      Measure.map_apply (encode_meas _ _) (initialSector_meas b)]
    simp [Set.preimage,initialSector,encode,hk]

def constantCell (x : Spin n) := Set.univ.pi (fun i => initialSector (x i))

theorem constantCell_meas (x : Spin n) : MeasurableSet (constantCell x) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => initialSector_meas _

theorem cell_mass (x : Spin n) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    (bareN n L Γ).real (constantCell x) = 1 / (2:ℝ)^n := by
  have : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  unfold Measure.real bareN constantCell
  rw [Measure.pi_pi]
  simp [initialSector_mass hL]

theorem constant_action {x : Spin n} {ω : Fin n → Loop} (hω : ω ∈ constantCell x)
    (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) : action L g ω = L * U g x := by
  have h (t : ℝ) : state ω t = x := by
    funext i
    have hi : (ω i).2.1 = 0 ∧ (ω i).1 = x i := Set.mem_univ_pi.mp hω i
    simp [state,value,hi.1,hi.2]
  simp [action,h,Measure.real,Real.volume_Icc,hL]

theorem zero_sector (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    productTerm L Γ g 0 = orderedTerm L Γ g 0 := by
  have hu : sector n 0 = ⋃ x, constantCell x := by
    ext ω
    simp only [sector,Set.mem_ofPred_eq,jumps,Nat.mul_eq_zero,show ¬ 2 = (0:ℕ) by decide,
      false_or,sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _),mem_univ,forall_true_left,
      Set.mem_iUnion,constantCell,Set.mem_univ_pi,initialSector]
    exact ⟨fun h => ⟨fun i => (ω i).1,fun i => ⟨h i,rfl⟩⟩,fun ⟨_,h⟩ i => (h i).1⟩
  have hd : Pairwise (Function.onFun Disjoint (@constantCell n)) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro ω hx hy
    apply hxy
    funext i
    exact (Set.mem_univ_pi.mp hx i).2.symm.trans (Set.mem_univ_pi.mp hy i).2
  unfold productTerm orderedTerm
  rw [hu,integral_iUnion_fintype constantCell_meas hd
    (fun _ => (reward_integrable g hL hΓ).integrableOn),sum_div]
  apply sum_congr rfl
  intro x _
  rw [setIntegral_congr_fun (constantCell_meas x) (g:=fun _ => Real.exp (L * U g x))
    (fun ω h => congrArg Real.exp (constant_action h g hL)),setIntegral_const,cell_mass _ hL hΓ]
  simp only [smul_eq_mul,loopTerm,iter,seed,if_true]
  ring

def parity (x : Spin n) : ℝ := ∏ i, spin x i
theorem parity_flip (x : Spin n) (i : Fin n) : parity (flip i x) = -parity x := by
  have h : spin (flip i x) i = - spin x i := by
    cases hh : x i <;> simp [spin,flip,hh]
  have he : ∏ j ∈ univ.erase i, spin (flip i x) j = ∏ j ∈ univ.erase i, spin x j := by
    apply prod_congr rfl
    intro j hj
    simp [spin,flip,(mem_erase.mp hj).1]
  unfold parity
  rw [← prod_erase_mul univ _ (mem_univ i),he,h,mul_neg,prod_erase_mul _ _ (mem_univ i)]

theorem parity_iter (V : Spin n → ℝ) (Γ : ℝ) (y : Spin n) (k : ℕ) (x : Spin n) (t : ℝ)
    (h : (-1:ℝ)^k * parity x ≠ parity y) : iter V Γ (seed y) k x t = 0 := by
  induction k generalizing x t with
  | zero =>
    have hxy : x ≠ y := by intro he; subst x; simp at h
    simp [iter,seed,hxy]
  | succ k ih =>
    have he (i : Fin n) (s : ℝ) : iter V Γ (seed y) k (flip i x) s = 0 := by
      apply ih
      rw [parity_flip]
      simpa [pow_succ,mul_assoc] using h
    simp [iter,nextJump,he]

theorem odd_sector (g : Couplings n p) (L Γ : ℝ) {k : ℕ} (hk : Odd k) :
    productTerm L Γ g k = orderedTerm L Γ g k := by
  have h0 : sector n k = ∅ := by
    ext ω
    simp only [sector,Set.mem_ofPred_eq,jumps,Set.notMem_empty,iff_false]
    obtain ⟨d,hd⟩ := hk
    omega
  have he (x : Spin n) : (-1:ℝ)^k * parity x ≠ parity x := by
    have hp : parity x ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
      unfold spin; split <;> norm_num
    rw [hk.neg_one_pow]
    intro hc; apply hp; linarith
  simp [productTerm,h0,orderedTerm,loopTerm,parity_iter _ _ _ _ _ _ (he _)]

/-- Missing positive even sectors of the finite-volume shuffle. -/
def PositiveEvenInterleaving : Prop := ∀ (n p : ℕ), 0 < n → 2 ≤ p →
  ∀ (L Γ : ℝ), 0 < L → 0 < Γ → ∀ (g : Couplings n p) (j : ℕ),
  productTerm L Γ g (2*(j+1)) = orderedTerm L Γ g (2*(j+1))
end Paper3
