import RR.Rate
open MeasureTheory Filter RR.Fourier RR.Transport
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
namespace RR.Process
noncomputable section
variable {I : Type} [Fintype I] {m : ℕ} [NeZero m] (P : Process I m)

def eps (n : ℕ) := ((2:ℝ)⁻¹)^n
def failure (n j : ℕ) := {v | eps n < P.envelope n j v}

theorem cost (l : Expands P.T) (n j : ℕ) :
    fairHaar.real (P.failure n j) ≤ 4*((4:ℝ)⁻¹)^n := by
  let A := iterate P.T (P.q n) n
  let D := iterate P.T (P.obsAt j) n
  let c := P.moment j
  have a := (P.q_bound n).iterates P.shift P.card_pos n
  have d := (P.obs_bound j).iterates P.shift P.card_pos n
  have b : MeasurableSet (P.failure n j) :=
    by
      have e : Measurable (fun x => |D x - c|) := by
        simp_rw [← Real.norm_eq_abs]
        exact (d.1.sub measurable_const).norm
      exact measurableSet_lt measurable_const (a.1.add e)
  have p : 0 ≤ c ∧ c ≤ ↑(1:ℕ) := by unfold c; rw [← P.obs_mean]; exact (P.obs_bound j).bounds
  have y := (d.centered p).int
  have s : (∫ v, (P.failure n j).indicator (fun _ => (eps n)^2) v ∂fairHaar) ≤
      ∫ v, 2*(A v)^2 + 2*(D v-c)^2 ∂fairHaar := by
    apply integral_mono ((integrable_const _).indicator b)
      ((a.sq.int.const_mul _).add (y.const_mul _))
    intro v
    change (P.failure n j).indicator (fun _ => (eps n)^2) v ≤ 2*(A v)^2 + 2*(D v-c)^2
    by_cases t : v ∈ P.failure n j
    · rw [Set.indicator_of_mem t]
      change eps n < A v + |D v - c| at t
      have h := pow_le_pow_left₀ (by unfold eps; positivity : 0 ≤ eps n) t.le 2
      nlinarith [sq_abs (D v-c),sq_nonneg (A v - |D v-c|)]
    rw [Set.indicator_of_notMem t]
    positivity
  rw [integral_indicator b,setIntegral_const,smul_eq_mul,
    integral_add (a.sq.int.const_mul _) (y.const_mul _),integral_const_mul,integral_const_mul] at s
  change _ ≤ 2 * second A + 2 * energyAt D c at s
  have h : second A ≤ (1/16)^n := (decrease (P.q_bound n) P.shift P.card_pos l n).trans
    (P.error_decay l n)
  have r : energyAt D c ≤ (1/16)^n := P.observation_decay l n j
  apply (mul_le_mul_iff_left₀ (by unfold eps; positivity : 0 < (eps n)^2)).mp
  refine s.trans ((show 2 * second A + 2 * energyAt D c ≤ 4 * (1/16)^n by linarith).trans ?_)
  unfold eps
  rw [mul_assoc,← pow_mul,mul_comm n 2,pow_mul,← mul_pow]
  norm_num

def missed (n : ℕ) := ⋃ j ∈ Finset.range n, P.failure n j

theorem total_cost (l : Expands P.T) (n : ℕ) :
    fairHaar (P.missed n) ≤ ENNReal.ofReal (4 * eps n) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply (measureReal_biUnion_finset_le (μ:=fairHaar) (Finset.range n) (P.failure n)).trans
  apply (Finset.sum_le_sum (fun j _ => P.cost l n j)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_left_comm,← mul_pow]
  unfold eps
  norm_num

theorem uniform_rate (l : Expands P.T) {W : Record → Record} (w : P.Reads W) :
    ∀ᵐ v ∂fairHaar, v ∉ P.B → ∃ N : ℕ, ∀ n ≥ N, ∀ j < n,
      |P.estimate v (W (P.H v)) j n - P.moment j| ≤ eps n := by
  have a : (∑' i, fairHaar (P.missed i)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum (P.total_cost l))
    simp only [eps,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ (2:ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat,
      ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_eventually_notMem a] with v hv
  obtain ⟨N,t⟩ := eventually_atTop.1 hv
  intro u
  refine ⟨N,fun n hn j hj => (P.estimate_bound w u n j).trans ?_⟩
  exact le_of_not_gt fun z => t n hn (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,z⟩)

def lower (p : ℕ) := p.unpair.2.unpair.1
def scale (p : ℕ) := p.unpair.2.unpair.2
def cut (p n : ℕ) (a : ℝ) :=
  (((lower p * 2^n + scale p : ℕ) : ℝ)) < ((scale p * 2^n : ℕ) : ℝ) * a

theorem cut_iff (p n : ℕ) (a : ℝ) :
    cut p n a ↔ (lower p:ℝ) < scale p * (a - eps n) := by
  unfold cut eps
  push_cast
  rw [inv_pow]
  field_simp
  constructor <;> intro h <;> linarith

omit [NeZero m] in
theorem read_cut {p N : ℕ} {u : ℕ → ℝ}
    (a : ∀ n ≥ N, p.unpair.1 < n → |u n - P.moment p.unpair.1| ≤ eps n) :
    p ∈ P.parameter ↔ ∃ n ≥ N, p.unpair.1 < n ∧ cut p n (u n) := by
  change (lower p:ℝ) < scale p * P.moment p.unpair.1 ↔ _
  simp_rw [cut_iff]
  constructor
  · intro l
    have z : Tendsto eps atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have t : Tendsto (fun n => (scale p:ℝ) * (P.moment p.unpair.1 - 2 * eps n)) atTop
        (𝓝 ((scale p:ℝ)*P.moment p.unpair.1)) := by
      simpa using ((tendsto_const_nhds (x:=P.moment p.unpair.1)).sub (z.const_mul 2)).const_mul
        (scale p:ℝ)
    obtain ⟨n,hn,s,b⟩ := ((eventually_ge_atTop N).and
      ((eventually_gt_atTop p.unpair.1).and (t.eventually (lt_mem_nhds l)))).exists
    exact ⟨n,hn,s,b.trans_le (mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (a n hn s)).1]) (by positivity))⟩
  rintro ⟨n,hn,s,b⟩
  exact b.trans_le (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (a n hn s)).2])
    (by positivity))
end
end RR.Process
