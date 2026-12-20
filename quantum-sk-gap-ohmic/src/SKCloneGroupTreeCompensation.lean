module
public import SKCloneActualGroupUpper
public import SKCloneGroupSplit
public import SKMTrialTree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

def cloneGroupTerminal (d : ℕ) (P ρ : Kern) (s : ℝ) : Fin d×Fin d→Kern :=
  fun ab=>if ab.1=ab.2 then ρ else s • P

theorem clone_group_terminal_trace (d : ℕ) (P ρ : Kern) (hP : ‖P‖=1) (β s : ℝ) :
    cloneGroupXi β (cloneGroupTerminal d P ρ s) =
      (β^2/2)*((d:ℝ)*‖ρ‖^2+((d:ℝ)^2-d)*s^2) := by
  unfold cloneGroupXi cloneGroupTerminal
  congr 1
  rw [Fintype.sum_prod_type]
  have ht (a b : Fin d) : ‖(if a=b then ρ else s • P)‖^2 =
      s^2+(if b=a then ‖ρ‖^2-s^2 else 0) := by
    by_cases h : a=b
    · subst b
      simp
    · simp [h,Ne.symm h,norm_smul,hP,Real.norm_eq_abs,sq_abs]
  simp_rw [ht,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp
  ring

theorem clone_group_trace_mono (d : ℕ) (P : Kern) (hP : ‖P‖=1)
    (β s : ℝ) (hs : 0≤s) {t u : ℝ} (ht : 0≤t) (h : t≤u) :
    cloneGroupXi β (cloneGroupPath d P s t)≤cloneGroupXi β (cloneGroupPath d P s u) := by
  simp_rw [clone_group_path_as_trace d P hP]
  have h₀ : 0≤(d:ℝ)^2-d := by
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · norm_num
    · have hd' : (1:ℝ)≤d := by exact_mod_cast (Nat.succ_le_of_lt hd)
      nlinarith [mul_nonneg (show 0≤(d:ℝ) by positivity) (sub_nonneg.mpr hd')]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht (ht.trans h)).mpr h) (by positivity))
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (le_min hs ht) (le_min hs (ht.trans h))).mpr
      (min_le_min_left s h)) h₀)

theorem clone_group_terminal_ge (d : ℕ) (P ρ : Kern) (hP : ‖P‖=1)
    (β s T : ℝ) (hs : s≤T) (ht : 0≤T) (hρ : T≤‖ρ‖) :
    cloneGroupXi β (cloneGroupPath d P s T)≤cloneGroupXi β (cloneGroupTerminal d P ρ s) := by
  rw [clone_group_path_as_trace d P hP,clone_group_terminal_trace d P ρ hP,min_eq_left hs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  gcongr

def cloneClockOne : ClockVector := (memLp_const (μ:=clock) (p:=2) (1:ℝ)).toLp _

theorem clone_static_rank_one {β : ℝ} (hβ : 0<β) :
    clockRank cloneClockOne cloneClockOne = probeMark hβ 0 := by
  have h : (cloneClockOne : ℝ→ℝ)=ᵐ[clock] fun _=>1 :=
    (memLp_const (μ:=clock) (p:=2) (1:ℝ)).coeFn_toLp
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ:=clock) (ν:=clock)).ae_eq h
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ:=clock) (ν:=clock)).ae_eq h
  apply Lp.ext
  filter_upwards [h₁,h₂,(separated_mem cloneClockOne cloneClockOne).coeFn_toLp,
    (osc_mem hβ 0).coeFn_toLp] with y h₁ h₂ hr ho
  simp only [clockRank,hr,separableTest,probeMark,ho,oscillator,abs_zero,thermal_zero]
  change cloneClockOne y.1=1 at h₁
  change cloneClockOne y.2=1 at h₂
  rw [h₁,h₂,mul_one]

theorem clone_static_probe_unit {β : ℝ} (hβ : 0<β) :
    ‖probeMark hβ 0‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have h : ∀ᵐ y ∂clock2,(probeMark hβ 0) y=(1:ℝ) := by
    filter_upwards [(osc_mem hβ 0).coeFn_toLp] with y hy
    simp only [probeMark,hy,oscillator,abs_zero,thermal_zero]
  have e : (∫ y,inner ℝ (probeMark hβ 0 y) (probeMark hβ 0 y) ∂clock2)=1 := by
    refine (integral_congr_ae ?_).trans (integral_const (μ:=clock2) (1:ℝ) |>.trans (by simp))
    filter_upwards [h] with y hy
    simp [hy]
  simpa using e

theorem clone_static_terminal_norm_floor {β T : ℝ} (hβ : 0<β) (ρ : Kern)
    (hρ : positiveClock (ρ-T • probeMark hβ 0)) : T≤‖ρ‖ := by
  have hp := hρ.2 cloneClockOne
  rw [clone_static_rank_one hβ,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    clone_static_probe_unit hβ,one_pow,mul_one] at hp
  have e := (le_abs_self (inner ℝ (probeMark hβ 0) ρ)).trans
    (abs_real_inner_le_norm (probeMark hβ 0) ρ)
  rw [clone_static_probe_unit hβ,one_mul] at e
  linarith only [e,hp]

def cloneCompProfile (n d k : ℕ) (β s : ℝ) (P ρ : Kern) (t : ℕ→ℝ) (j : ℕ) : ℝ :=
  (n:ℝ)*cloneGroupXi β (if j≤k then cloneGroupPath d P s (t j) else cloneGroupTerminal d P ρ s)

theorem clone_comp_profile_zero (n d k : ℕ) (β s : ℝ) (P ρ : Kern)
    (t : ℕ→ℝ) (ht : t 0=0) (hs : 0≤s) :
    cloneCompProfile n d k β s P ρ t 0=0 := by
  unfold cloneCompProfile cloneGroupPath cloneGroupXi
  simp [ht,min_eq_right hs]

theorem clone_comp_profile_mono (n d k : ℕ) (β s : ℝ) (P ρ : Kern)
    (t : ℕ→ℝ) (ht : t 0=0) (hs : 0≤s) (hP : ‖P‖=1)
    (hT : s≤t k) (hρ : t k≤‖ρ‖) (hm : Monotone t) :
    Monotone (cloneCompProfile n d k β s P ρ t) := by
  have ht₀ j : 0≤t j := ht ▸ hm (Nat.zero_le j)
  intro i j hij
  unfold cloneCompProfile
  by_cases hj : j≤k
  · rw [if_pos (hij.trans hj),if_pos hj]
    exact mul_le_mul_of_nonneg_left (clone_group_trace_mono d P hP β s hs (ht₀ _) (hm hij))
      (Nat.cast_nonneg _)
  · rw [if_neg hj]
    by_cases hi : i≤k
    · rw [if_pos hi]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (clone_group_trace_mono d P hP β s hs (ht₀ _) (hm hi)).trans
        (clone_group_terminal_ge d P ρ hP β s (t k) hT (ht₀ _) hρ)
    · rw [if_neg hi]

/-- The finite R102 clone scalar compensator is constructed,
    not assumed: leaf-covariance from nonnegative explicit
    increments, including the final dynamic diagonal jump.
    The single input on ρ is the physical T≤‖ρ‖ consequence
    of the admissible terminal operator. -/
theorem clone_original_compensation_realized (n d k m : ℕ) (β s : ℝ) (P ρ : Kern)
    (t : ℕ→ℝ) (ht : t 0=0) (hs : 0≤s) (hP : ‖P‖=1) (hT : s≤t k)
    (hρ : t k≤‖ρ‖) (hm : Monotone t) (c : LeafCode m) :
    let Y := trialLoad k c (cloneCompProfile n d k β s P ρ t)
    let D := fun x y=>if trialDepth k c x y≤k then
      cloneGroupPath d P s (t (trialDepth k c x y)) else cloneGroupTerminal d P ρ s
    ∀ x y, (∑ j,Y j x*Y j y)=(n:ℝ)*cloneGroupXi β (D x y) := by
  intro Y D x y
  exact leaf_cov k c _ (clone_comp_profile_zero n d k β s P ρ t ht hs)
    (clone_comp_profile_mono n d k β s P ρ t ht hs hP hT hρ hm) x y

theorem clone_original_compensation_true_diag (d k m : ℕ) (s : ℝ) (P ρ : Kern)
    (t : ℕ→ℝ) (c : LeafCode m) (x : Fin m) :
    (if trialDepth k c x x≤k then cloneGroupPath d P s (t (trialDepth k c x x))
        else cloneGroupTerminal d P ρ s) = cloneGroupTerminal d P ρ s := by
  rw [trialDepth,Nat.findGreatest_eq (P:=sameStart c x x) (by intro t _;rfl),if_neg (by omega)]

end SK
end
end
#print axioms SK.clone_original_compensation_realized
#print axioms SK.clone_original_compensation_true_diag
