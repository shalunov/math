module

public import SKRight17
public import SKR102PositiveMarkSupport
public import SKStaticExp

@[expose] public section


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators

namespace SK

set_option maxHeartbeats 900000

/-- Sufficient physical two-pin input: one pin at the root, the other
strictly inside the unchanged original marked circle. Endpoints are
null in the clock comparison, so no general rotation is needed. -/
def R102FixedMarkRootedFilmGauge (Γ β : ℝ) (K : Kern) : Prop :=
  ∀ (n : ℕ), 0<n → ∀ (g : Sample n) (v : Cube n) (θ : ℝ) {a : ℝ},
    a∈Ioo (0:ℝ) β →
    (∫ p, Real.exp (θ*(film v p 0-film v p a)) ∂tiltedPathLaw Γ β K g) ≤
      tiltBill n Γ β θ

private theorem r102_rooted_mgf_amgm {n : ℕ} {Γ β : ℝ}
    (hb : 0<β) (μ : Measure (History n)) [IsProbabilityMeasure μ]
    (v : Cube n) (θ : ℝ)
    (h : ∀ η {u : ℝ}, u∈Ioo (0:ℝ) β →
      (∫ p, Real.exp (η*(film v p 0-film v p u)) ∂μ)≤tiltBill n Γ β η)
    {a b : ℝ} (ha : a∈Ioo (0:ℝ) β) (hq : b∈Ioo (0:ℝ) β) :
    (∫ p, Real.exp (θ*(film v p a-film v p b)) ∂μ) ≤ tiltBill n Γ β (2*θ) := by
  have t (u : ℝ) : Tame (fun p : History n=>film v p u) := by
    have e : β*(u/β)=u := by field_simp [hb.ne']
    simpa only [e] using tame_col (film_tame v β) (u/β)
  let U (p : History n) := Real.exp ((-(2*θ))*(film v p 0-film v p a))
  let V (p : History n) := Real.exp ((2*θ)*(film v p 0-film v p b))
  have uI : Integrable U μ := tame_int (tame_exp (tame_mul (tame_const (-(2*θ))) (tame_sub (t 0) (t a))))
  have vI : Integrable V μ := tame_int (tame_exp (tame_mul (tame_const (2*θ)) (tame_sub (t 0) (t b))))
  have wI : Integrable (fun p=>Real.exp (θ*(film v p a-film v p b))) μ :=
    tame_int (tame_exp (tame_mul (tame_const θ) (tame_sub (t a) (t b))))
  have uL : (∫ p,U p ∂μ)≤tiltBill n Γ β (2*θ) := by
    simpa only [U,tiltBill,Real.cosh_neg] using h (-(2*θ)) ha
  have vL : (∫ p,V p ∂μ)≤tiltBill n Γ β (2*θ) := h (2*θ) hq
  calc
    _ ≤ ∫ p, (1/2:ℝ)*(U p+V p) ∂μ := by
      apply integral_mono wI ((uI.add vI).const_mul (1/2))
      intro p
      let x := Real.exp (θ*(film v p a-film v p 0))
      let y := Real.exp (θ*(film v p 0-film v p b))
      have e0 : Real.exp (θ*(film v p a-film v p b))=x*y := by
        unfold x y
        rw [←Real.exp_add]
        congr 1
        ring
      have e1 : U p=x^2 := by
        unfold U x
        rw [pow_two,←Real.exp_add]
        congr 1
        ring
      have e2 : V p=y^2 := by
        unfold V y
        rw [pow_two,←Real.exp_add]
        congr 1
        ring
      change Real.exp (θ*(film v p a-film v p b)) ≤ (1/2:ℝ)*(U p+V p)
      rw [e0,e1,e2]
      nlinarith only [sq_nonneg (x-y)]
    _ = (1/2)*((∫ p,U p ∂μ)+(∫ p,V p ∂μ)) := by rw [integral_const_mul,integral_add uI vI]
    _ ≤ _ := by
      change (∫ p,U p ∂μ)≤tiltBill n Γ β (2*θ) at uL
      change (∫ p,V p ∂μ)≤tiltBill n Γ β (2*θ) at vL
      linarith only [uL,vL]

private theorem r102_film_projection_of_same_mgf {n : ℕ} {β : ℝ}
    (hn : 0<n) (hb : 0<β) (μ : Measure (History n)) [IsProbabilityMeasure μ]
    (v : Cube n) (θ B : ℝ)
    (h : ∀ {a b : ℝ}, a∈Ioo (0:ℝ) β → b∈Ioo (0:ℝ) β →
      (∫ p,Real.exp (θ*(film v p a-film v p b)) ∂μ)≤B) :
    (∫ p,Real.exp (θ*n*clockVar clock (fun t=>overlap (spinPath p (β*t)) v)) ∂μ) ≤
      2*B := by
  have hcost : ∀ᵐ y ∂clock2,
      (∫ p,Real.exp (θ/n*filmCost β v p y) ∂μ)≤2*B := by
    have C : ∀ᵐ y ∂clock2, y.1∈Ioo (0:ℝ) 1 ∧ y.2∈Ioo (0:ℝ) 1 := by
      unfold clock2 clock
      rw [←restrict_Ioo_eq_restrict_Ioc,Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [C] with y hy
    have m (u : ℝ) (e : u∈Ioo (0:ℝ) 1) : β*u∈Ioo (0:ℝ) β :=
      ⟨mul_pos hb e.1,mul_lt_of_lt_one_right hb e.2⟩
    have a := tame_col (film_tame v β) y.1
    have b := tame_col (film_tame v β) y.2
    unfold filmCost
    exact cross_mgf (μ:=μ) (fun p=>film v p (β*y.1)) (fun p=>film v p (β*y.2))
      θ n (B) a b (fun p=>overlap_le hn (spinPath p (β*y.1)) v)
      (h (m _ hy.1) (m _ hy.2)) (h (m _ hy.2) (m _ hy.1))
  have a := mix_tail (μ:=μ) (ν:=clock2)
    (f:=fun p y=>θ/n*filmCost β v p y)
    (tame_mul (tame_const _) (cost_tame β v)) hcost
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p=>?_))) a
  change Real.exp (θ*n*clockVar clock (fun t=>film v p (β*t)/n))=_
  rw [integral_const_mul,var_div,var_diff clock (tame_row (film_tame v β) p)]
  unfold filmCost
  congr 1
  field_simp

private theorem r102_film_one_projection_mgf {n : ℕ} {β : ℝ}
    (hn : 0<n) (hb : 0<β) (μ : Measure (History n)) [IsProbabilityMeasure μ] (θ B : ℝ)
    (h : ∀ (v : Cube n) {a b : ℝ}, a∈Ioo (0:ℝ) β → b∈Ioo (0:ℝ) β →
      (∫ p,Real.exp (θ*(film v p a-film v p b)) ∂μ)≤B) :
    (∫ z,Real.exp (θ*n*partSq β z) ∂μ.prod μ)≤2*B := by
  have s := tame_exp (tame_mul (tame_const (θ*n)) (part_tame β n))
  rw [integral_prod_symm _ (tame_int s)]
  refine (integral_mono (tame_int (tame_avg (tame_swap s) μ))
    (integrable_const (2*B)) (fun q=>?_)).trans_eq (by simp)
  let f := fun (p : History n) (t : ℝ)=>θ*n*clockVar clock (fun u=>crossQ β p q (u,t))
  have r : Tame (Function.uncurry f) :=
    tame_mul (tame_const (θ*n)) (pair_tame (r:=fun a : History n×ℝ=>((a.1,q),a.2))
      (tame_var (slice_tame β n) clock) ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have e := mix_tail (μ:=μ) (ν:=clock) (f:=f) r (Eventually.of_forall
    (fun t=>r102_film_projection_of_same_mgf hn hb μ (spinPath q (β*t)) θ B (h _)))
  simpa only [f,integral_const_mul,partSq] using e

/-- The two projection calculations are measure-theoretic and do not
assume unmarked Gibbs. Apply them to two replicas of exactly the same
normalized marked law. -/
theorem r102_film_to_original_pair_mgf {n : ℕ} {β θ : ℝ}
    (hn : 0<n) (hb : 0<β) (hθ : 0<θ)
    (μ : Measure (History n)) [IsProbabilityMeasure μ] (B : ℝ)
    (h : ∀ (v : Cube n) {a b : ℝ}, a∈Ioo (0:ℝ) β → b∈Ioo (0:ℝ) β →
      (∫ p,Real.exp (θ*(film v p a-film v p b)) ∂μ)≤B) :
    (∫ z,Real.exp (θ*n/2*nonstaticSq β z) ∂μ.prod μ)≤4*B := by
  have e := tame_mul (tame_const (θ*n)) (part_tame β n)
  have l := r102_film_one_projection_mgf hn hb μ θ B h
  have k : (∫ z,Real.exp (θ*n*partSq β z.swap) ∂μ.prod μ)≤2*B := by
    rw [integral_prod_swap (f:=fun z : Replicas n=>Real.exp (θ*n*partSq β z))]
    exact l
  rw [show 4*B = 2*(2*B) by ring]
  refine exp_either (tame_mul (tame_const (θ*n/2)) (nonstatic_tame β n))
    e (tame_swap e) (fun z=>?_) l k
  have u := mul_le_mul_of_nonneg_left (nonstatic_split β z) (show 0≤θ*n by positivity)
  by_cases a : θ*n/2*nonstaticSq β z≤θ*n*partSq β z
  · exact Or.inl a
  · right
    change _≤θ*n*partSq β z.swap
    linarith

/-- For the whole marked family, the decay coefficients depend only on
Γ, β and this tolerance. In particular the volume threshold is uniform
in the oscillator cutoff and the strengths. -/
theorem r102_original_static_rate_uniform_of_film {Γ β ε : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (he : 0<ε) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ (K : Kern),
      R102FixedMarkRootedFilmGauge Γ β K → ∀ g : Sample n,
      ((tiltedPathLaw Γ β K g).prod (tiltedPathLaw Γ β K g)).real (nonstaticEvent β ε n)≤
        Real.exp (-(a*n)) := by
  obtain ⟨η,hη,u⟩ := tilt_choice (show 0<ε/2 by positivity) Γ β
  let θ := η/2
  have ht : 0<θ := by unfold θ; positivity
  have hθ : 2*θ=η := by unfold θ; ring
  have u' : β*Γ*(Real.cosh (2*θ)-1)<θ/2*ε^2 := by
    rw [hθ]
    exact u.trans_le (by unfold θ; nlinarith only [mul_nonneg hη.le (sq_nonneg ε)])
  obtain ⟨a,p,w⟩ := four_absorb u' 
  refine ⟨a,p,?_⟩
  filter_upwards [eventually_gt_atTop 0,w] with n hn z K h g
  let μ := tiltedPathLaw Γ β K g
  have : IsProbabilityMeasure μ := tilted_prob hg hb K g
  have b := (exp_markov (μ:=μ.prod μ) (nonstatic_tame β n)
    (show 0<θ*n/2 by positivity) (ε^2)).trans
    (r102_film_to_original_pair_mgf hn hb ht μ (tiltBill n Γ β (2*θ))
      (fun v=>r102_rooted_mgf_amgm hb μ v θ (fun η {u} hu=>h n hn g v η (a:=u) hu)))
  rw [show (n:ℝ)*(β*Γ*(Real.cosh (2*θ)-1)) = β*Γ*n*(Real.cosh (2*θ)-1) by ring,
    show (n:ℝ)*(θ/2*ε^2)=θ*n/2*ε^2 by ring] at z
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp (b.trans z)

theorem r102_original_static_of_own_film {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {K : Kern} (h : R102FixedMarkRootedFilmGauge Γ β K) :
    RayPhysicalStatic Γ β K := by
  intro ε he
  obtain ⟨a,ha,e⟩ := r102_original_static_rate_uniform_of_film hg hb he
  exact ⟨a,ha,e.mono (fun _ en=>en K h)⟩

/-- Genuine fixed-n normalized cutoff convergence on the exact pair event.
The rate was uniform BEFORE taking the cutoff limit. The only density
factor is exp(4 n ‖K−K_m‖), converging to one at this fixed n. -/
theorem r102_original_static_of_uniform_film_cutoffs {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) {K : Kern} {J : ℕ→Kern}
    (hJ : Tendsto J atTop (𝓝 K))
    (filmK : ∀ m,R102FixedMarkRootedFilmGauge Γ β (J m)) : RayPhysicalStatic Γ β K := by
  intro ε he
  obtain ⟨a,ha,e⟩ := r102_original_static_rate_uniform_of_film hg hb he
  refine ⟨a,ha,?_⟩
  filter_upwards [e] with n hn g
  have : IsProbabilityMeasure (tiltedPathLaw Γ β K g) := tilted_prob hg hb K g
  let B := Real.exp (-(a*n))
  let A := nonstaticEvent β ε n
  have h0 : Tendsto (fun m=>‖K-J m‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x:=K)).sub hJ).norm
  have e0 := (Real.continuous_exp.continuousAt.tendsto.comp
    (((h0.const_mul (n:ℝ)).const_mul 2).const_mul 2)).mul_const B
  have hl : Tendsto (fun m=>Real.exp (2*(2*((n:ℝ)*‖K-J m‖)))*B) atTop (𝓝 B) := by
    simpa only [Function.comp_apply,mul_zero,Real.exp_zero,one_mul] using e0
  apply ge_of_tendsto hl
  filter_upwards with m
  have : IsProbabilityMeasure (tiltedPathLaw Γ β (J m) g) := tilted_prob hg hb (J m) g
  exact (cost_prod (original_linear_mark_cost hg hb g K (J m)) A).trans
    (mul_le_mul_of_nonneg_left (hn (J m) (filmK m) g) (Real.exp_pos _).le)

/-- Exact first finite physical obligation for the printed positive
oscillator family. No harmonic cutoff depends on tolerance or volume. -/
def R102FinitePositiveOscillatorFilmGauge (Γ β : ℝ) (hb : 0<β) : Prop :=
  ∀ (m : ℕ) (u w : Fin m→ℝ), (∀ j,0<u j) → (∀ j,0<w j) →
    R102FixedMarkRootedFilmGauge Γ β (∑ j : Fin m,u j • probeMark hb (w j))

theorem r102_original_static_of_summable_positive_oscillators {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (finiteGauge : R102FinitePositiveOscillatorFilmGauge Γ β hb)
    (u w : ℕ→ℝ) (hu : ∀ j,0<u j) (hw : ∀ j,0<w j)
    (hSum : Summable (fun j=>u j • probeMark hb (w j))) :
    RayPhysicalStatic Γ β (∑' j,u j • probeMark hb (w j)) := by
  apply r102_original_static_of_uniform_film_cutoffs hg hb hSum.hasSum.tendsto_sum_nat
  intro m
  have heq := Fin.sum_univ_eq_sum_range (fun j : ℕ=>u j • probeMark hb (w j)) m
  rw [←heq]
  exact finiteGauge m (fun j=>u j) (fun j=>w j) (fun j=>hu j) (fun j=>hw j)

end SK

#print axioms SK.r102_film_to_original_pair_mgf
#print axioms SK.r102_original_static_rate_uniform_of_film
#print axioms SK.r102_original_static_of_own_film
#print axioms SK.r102_original_static_of_uniform_film_cutoffs
#print axioms SK.r102_original_static_of_summable_positive_oscillators
