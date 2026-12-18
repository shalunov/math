module

public import UnfrozenTrialSigns
public import Paper3.AuxGuard
public import Paper3.Replica

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenLower

def pack {n : ℕ} (u : Fin n → Clocks) (b : Spin n) : Paths n :=
  fun i => (b i,u i)

def atPhase {n : ℕ} (u : Fin n → Clocks) (t : ℝ) : Spin n ≃ Spin n where
  toFun b i := xor (b i) (phase (u i) t)
  invFun b i := xor (b i) (phase (u i) t)
  left_inv b := by funext i; dsimp; cases b i <;> cases phase (u i) t <;> rfl
  right_inv b := by funext i; dsimp; cases b i <;> cases phase (u i) t <;> rfl

theorem state_phase {n : ℕ} (u : Fin n → Clocks) (b : Spin n) (t : ℝ) :
    state (pack u b) t = atPhase u t b := by
  funext i
  exact value_phase (b i) (u i) t

def clockCalendar {n : ℕ} (u : Fin n → Clocks) : Finset ℝ :=
  calendar (pack u (fun _ => false))

theorem calendar_eq {n : ℕ} (u : Fin n → Clocks) (b : Spin n) :
    calendar (pack u b) = clockCalendar u := rfl

theorem clockCalendar_nonempty {n : ℕ} (u : Fin n → Clocks) : (clockCalendar u).Nonempty :=
  ⟨0,Finset.mem_insert_self _ _⟩

def calPairs {n : ℕ} (u v : Fin n → Clocks) : Finset (ℝ × ℝ) :=
  (clockCalendar u).product (clockCalendar v)

theorem calPairs_nonempty {n : ℕ} (u v : Fin n → Clocks) : (calPairs u v).Nonempty := by
  exact (clockCalendar_nonempty u).product (clockCalendar_nonempty v)

def qPair {n : ℕ} (u v : Fin n → Clocks) (b c : Spin n) (z : ℝ × ℝ) : ℝ :=
  |overlap (state (pack u b) z.1) (state (pack v c) z.2)|

def peakQ {n : ℕ} (u v : Fin n → Clocks) (b c : Spin n) : ℝ :=
  (calPairs u v).sup' (calPairs_nonempty u v) (qPair u v b c)

theorem peakQ_witness {n : ℕ} (u v : Fin n → Clocks) (b c : Spin n) :
    ∃ z ∈ calPairs u v, peakQ u v b c = qPair u v b c z :=
  Finset.exists_mem_eq_sup' (s:=calPairs u v) (calPairs_nonempty u v) (qPair u v b c)

theorem peakQ_range {n : ℕ} (hn : 0 < n) (u v : Fin n → Clocks) (b c : Spin n) :
    peakQ u v b c ∈ Icc (0:ℝ) 1 := by
  obtain ⟨z,_,hz⟩ := peakQ_witness u v b c
  rw [hz]
  exact High.admissible hn _ _

theorem actual_le_peak {n : ℕ} (u v : Fin n → Clocks) (b c : Spin n)
    (hu : ∀ i, (u i).1 ≤ 1) (hv : ∀ i, (v i).1 ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    qPair u v b c (s,t) ≤ peakQ u v b c := by
  obtain ⟨s',hs',_,_,h₁⟩ := calendar_cover (pack u b) hu hs
  obtain ⟨t',ht',_,_,h₂⟩ := calendar_cover (pack v c) hv ht
  have hz : (s',t') ∈ calPairs u v := Finset.mem_product.mpr ⟨hs',ht'⟩
  have hq := Finset.le_sup' (f:=qPair u v b c) hz
  simpa only [peakQ,qPair,h₁,h₂] using hq

theorem single_column_moment {n : ℕ} (hn : 0 < n) (x : Spin n)
    (v : Fin n → Clocks) (t : ℝ) :
    (∑ c : Spin n, Real.exp ((n:ℝ) * High.rate |overlap x (state (pack v c) t)|)) ≤
      (2:ℝ)^n*((n:ℝ)+1) := by
  simp_rw [state_phase]
  rw [(atPhase v t).sum_comp (fun c => Real.exp ((n:ℝ) * High.rate |overlap x c|))]
  exact High.all_weights hn x

theorem exponential_peak_le_calendar {n : ℕ} (u v : Fin n → Clocks) (b c : Spin n) :
    Real.exp ((n:ℝ) * High.rate (peakQ u v b c)) ≤
    ∑ z ∈ calPairs u v, Real.exp ((n:ℝ) * High.rate (qPair u v b c z)) := by
  obtain ⟨z,hz,h⟩ := peakQ_witness u v b c
  rw [h]
  exact Finset.single_le_sum (f:=fun i => Real.exp ((n:ℝ) * High.rate (qPair u v b c i)))
    (fun i _ => (Real.exp_pos _).le) hz

/-- Finite conditional second moment, exact polynomial; no estimate of majority signs. -/
theorem sign_average_peak {n : ℕ} (hn : 0 < n) (u v : Fin n → Clocks) (b : Spin n) :
    (∑ c : Spin n, Real.exp ((n:ℝ) * High.rate (peakQ u v b c))) / ((2:ℝ)^n) ≤
      ((n:ℝ)+1) * (2*(n:ℝ)+1)^2 := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => exponential_peak_le_calendar u v b c)
  rw [Finset.sum_comm] at hs
  have he := Finset.sum_le_sum (s:=calPairs u v) (fun z _ =>
    single_column_moment hn (state (pack u b) z.1) v z.2)
  have hcard : ((calPairs u v).card:ℝ) ≤ (2*(n:ℝ)+1)^2 := by
    have c₁ := calendar_card (pack u (fun _ => false))
    have c₂ := calendar_card (pack v (fun _ => false))
    have h : (calPairs u v).card ≤ (2*n+1)^2 := by
      unfold calPairs
      calc
        _ = (clockCalendar u).card * (clockCalendar v).card :=
          Finset.card_product .. 
        _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul c₁ c₂
    exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  refine hs.trans (he.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (2*(n:ℝ)+1)^2 * ((2:ℝ)^n*((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

def fairVector (n : ℕ) : Measure (Spin n) :=
  Measure.pi (fun _ : Fin n => fairInit)

instance (n : ℕ) : IsProbabilityMeasure (fairVector n) := by unfold fairVector; infer_instance

theorem fairInit_singleton (b : Bool) : fairInit {b} = ENNReal.ofReal (1/2:ℝ) := by
  cases b <;> simp [fairInit,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply',smul_eq_mul]

theorem fairVector_singleton {n : ℕ} (b : Spin n) :
    (fairVector n).real {b} = (1:ℝ)/2^n := by
  rw [Measure.real, fairVector, Measure.pi_singleton]
  simp_rw [fairInit_singleton]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num),div_pow,one_pow]

theorem fair_integral {n : ℕ} (f : Spin n → ℝ) :
    (∫ b, f b ∂fairVector n) = (∑ b, f b) / ((2:ℝ)^n) := by
  have hi : Integrable f (fairVector n) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
      (∑ b, ‖f b‖) (.of_forall fun b =>
        Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ b))
  rw [integral_fintype hi]
  simp_rw [fairVector_singleton,smul_eq_mul,← Finset.mul_sum]
  ring

theorem actual_fair_peak_moment {n : ℕ} (hn : 0 < n) (u v : Fin n → Clocks) (b : Spin n) :
    (∫ c, Real.exp ((n:ℝ) * High.rate (peakQ u v b c)) ∂fairVector n) ≤
      ((n:ℝ)+1) * (2*(n:ℝ)+1)^2 := by
  rw [fair_integral]
  exact sign_average_peak hn u v b

/-- Finite clipped bound from the Pass 4 phase guard and the exact trial calendar maximum. -/
theorem clipped_conditional_moment {n p : ℕ} (hn : 0 < n)
    (u v : Fin n → Clocks) (b : Spin n)
    {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (V U : Spin n → ℝ)
    (hV : ∀ c, 0 ≤ V c ∧ V c ≤ L^2)
    (hU : ∀ c, U c ≤ L^2*(peakQ u v b c)^p/2)
    (hguard : ∀ r ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ k → k ≤ L^2*r^p/2 →
      High.cap L k δ ≤ High.rate r)
    (F : Spin n → ℝ)
    (hF : ∀ c, F c ≤ if U c ≤ 0 then 1 else
      Real.exp ((n:ℝ) * High.clip (V c) (U c) δ)) :
    (∫ c, F c ∂fairVector n) ≤ ((n:ℝ)+1) * (2*(n:ℝ)+1)^2 := by
  rw [fair_integral]
  refine le_trans ?_ (sign_average_peak hn u v b)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro c _
  apply (hF c).trans
  have hr := peakQ_range hn u v b c
  split
  · exact Real.one_le_exp (mul_nonneg (by positivity)
      ((sq_nonneg (peakQ u v b c) |> fun h => div_nonneg h (by norm_num)).trans
        (High.quadratic hr)))
  · rename_i hc
    have hpos := (lt_of_not_ge hc).le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      ((High.clipping hL (hV c).1 (hV c).2 hpos hδ).trans
        (hguard _ hr _ hpos (hU c))) (by positivity)


theorem spin_occurs_of_occupation {n : ℕ} (L : ℝ) (path : Paths n) (x : Spin n)
    (h : occupation L path x ≠ 0) : ∃ t ∈ Icc 0 L, state path t = x := by
  by_contra! hh
  apply h
  unfold occupation
  calc
    _ = ∫ _t in Icc (0:ℝ) L, (0:ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
      rw [if_neg (hh t ht)]
    _ = 0 := integral_zero _ _

theorem covariance_peak_bound {n p : ℕ} (hn : 0 < n) (u v : Fin n → Clocks) (b c : Spin n)
    (hu : ∀ i, (u i).1 ≤ 1) (hv : ∀ i, (v i).1 ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    actionCov p L (pack u b) (pack v c)/n ≤ L^2 * (peakQ u v b c)^p / 2 := by
  let x := pack u b
  let y := pack v c
  let r := peakQ u v b c
  have hr := peakQ_range hn u v b c
  have hm (i j : Spin n) :
      occupation L x i * occupation L y j * overlap i j ^ p ≤
        occupation L x i * occupation L y j * r^p := by
    by_cases hi : occupation L x i = 0
    · simp [hi]
    by_cases hj : occupation L y j = 0
    · simp [hj]
    obtain ⟨s,hs,hxs⟩ := spin_occurs_of_occupation L x i hi
    obtain ⟨t,ht,hyt⟩ := spin_occurs_of_occupation L y j hj
    have hb := actual_le_peak u v b c hu hv hs.1 ht.1
    change |overlap (state x s) (state y t)| ≤ r at hb
    rw [hxs,hyt] at hb
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (occupation_nonneg _ _ _) (occupation_nonneg _ _ _))
    calc
      overlap i j ^ p ≤ |overlap i j ^ p| := le_abs_self _
      _ ≤ r^p := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb _
  have hx :
      (∑ i, ∑ j, occupation L x i * occupation L y j * overlap i j ^ p) ≤ L^2 * r^p := by
    calc
      _ ≤ ∑ i, ∑ j, occupation L x i * occupation L y j * r^p :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hm i j
      _ = (∑ i, occupation L x i) * ((∑ j, occupation L y j) * r^p) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [occupation_total hL, occupation_total hL]; ring
  rw [cov_overlap,div_le_iff₀ (show (0:ℝ)<n by positivity)]
  change (n:ℝ)/2 * (∑ i, ∑ j, occupation L x i * occupation L y j * overlap i j ^ p)
     ≤ L^2*r^p/2*(n:ℝ)
  nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (n:ℝ) by positivity)]

#print axioms covariance_peak_bound

#print axioms actual_le_peak
#print axioms single_column_moment
#print axioms sign_average_peak
#print axioms fair_integral
#print axioms actual_fair_peak_moment
#print axioms clipped_conditional_moment
end Paper3.UnfrozenLower
