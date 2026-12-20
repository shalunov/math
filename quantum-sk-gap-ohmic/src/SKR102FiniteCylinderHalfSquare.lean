module

public import SKR102PositiveOscillatorHalfWeight

@[expose] public section


noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Micro WardSpectral
open scoped ENNReal Topology RealInnerProductSpace
namespace SK

private theorem cylinderEval_tame {n : ℕ} {S : Finset ℝ} {F : (ℝ→Cube n)→ℝ}
    (hF : DependsAt S F) (τ : ℝ→ℝ) :
    Tame (fun p : History n=>F (fun t=>spinPath p (τ t))) := by
  classical
  let tab : (↥S→Cube n)→ℝ := fun z=>F (fillTimes S z)
  let read : History n→ (↥S→Cube n) := fun p t=>spinPath p (τ t.val)
  have mRead : Measurable read := Measurable.of_eval fun t=>
    (measurable_pi_apply (a:=τ t.val)).comp spin_meas
  have e (p : History n) : F (fun t=>spinPath p (τ t))=tab (read p) := by
    apply hF _ _
    intro t ht
    simp only [read,fillTimes,dif_pos ht]
  refine ⟨?_,∑ z : ↥S→Cube n,|tab z|,fun p=>?_⟩
  · simp_rw [e]
    exact (measurable_of_finite tab).comp mRead
  · change |F (fun t=>spinPath p (τ t))|≤_
    rw [e p]
    exact Finset.single_le_sum (fun i _=>abs_nonneg (tab i)) (Finset.mem_univ (read p))

private theorem reflected_tame {n : ℕ} {S : Finset ℝ} {F : (ℝ→Cube n)→ℝ}
    (hF : DependsAt S F) (β : ℝ) : Tame (reflectedPair β F) :=
  tame_mul (cylinderEval_tame hF id) (cylinderEval_tame hF (fun t=>β-t))

private theorem exp_tame {P : Type} [MeasurableSpace P] {F : P→ℝ} (hF : Tame F) :
    Tame (fun p=>Real.exp (F p)) := by
  obtain ⟨m,b,B⟩ := hF
  exact ⟨m.exp,Real.exp b,fun p=>(abs_of_nonneg (Real.exp_pos _).le).trans_le
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (B p)))⟩

private theorem reflected_weighted_series {P : Type} [MeasurableSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {A V : P→ℝ} (hA : Tame A) (hV : Tame V) :
    HasSum (fun k : ℕ => (∫ p,(A p)^k*V p ∂μ)/(k.factorial:ℝ))
      (∫ p,Real.exp (A p)*V p ∂μ) := by
  have e (t : ℝ) : HasSum (fun k : ℕ=>t^k/k.factorial) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  obtain ⟨mA,bA,hbA⟩ := hA
  obtain ⟨mV,bV,hbV⟩ := hV
  simp_rw [← integral_div]
  refine hasSum_integral_of_dominated_convergence
    (fun k (_ : P)=>bA^k/(k.factorial:ℝ)*bV)
    (fun k=>(((mA.pow_const k).mul mV).div_const _).aestronglyMeasurable)
    (fun k=>Eventually.of_forall fun p=>?_)
    (Eventually.of_forall fun _=>((e bA).mul_right bV).summable) (integrable_const _)
    (Eventually.of_forall fun p=>?_)
  · rw [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ)≤_)]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hbA p) _) (hbV p) (abs_nonneg _)
        (pow_nonneg ((abs_nonneg _).trans (hbA p)) _))
      (Nat.cast_nonneg _)
  · apply ((e (A p)).mul_right (V p)).congr_fun
    intro k
    rw [div_mul_eq_mul_div]

/-- Reflection positivity on one fixed finite half-clock support. -/
def CylinderHalfPositive {n : ℕ} (β : ℝ) (μ : Measure (History n)) (S : Finset ℝ)
    (W : History n→ℝ) : Prop :=
  ∀ F : (ℝ→Cube n)→ℝ, DependsAt S F → 0≤∫ p,W p*reflectedPair β F p ∂μ

/-- Add one positive rank-one cross-half interaction to an exact
reflection-positive finite cylinder weight. This is the Gaussian
half-square identity proved via its absolutely dominated power series. -/
theorem r102_half_positive_exp_rankone {n : ℕ} {β : ℝ}
    {μ : Measure (History n)} [IsFiniteMeasure μ] {S : Finset ℝ} {W : History n→ℝ}
    (tW : Tame W) (hW : CylinderHalfPositive β μ S W)
    {G : (ℝ→Cube n)→ℝ} (hG : DependsAt S G) :
    Tame (fun p=>W p*Real.exp (reflectedPair β G p)) ∧
      CylinderHalfPositive β μ S (fun p=>W p*Real.exp (reflectedPair β G p)) := by
  refine ⟨tame_mul tW (exp_tame (reflected_tame hG β)),?_⟩
  intro F hF
  have series := reflected_weighted_series μ (reflected_tame hG β)
    (tame_mul tW (reflected_tame hF β))
  have e : 0≤∫ p,Real.exp (reflectedPair β G p)*(W p*reflectedPair β F p) ∂μ := by
    rw [← series.tsum_eq]
    apply tsum_nonneg
    intro k
    apply div_nonneg _ (Nat.cast_nonneg _)
    have D : DependsAt S (fun s=>F s*(G s)^k) :=
      fun a b eq=>by
        change F a*(G a)^k=F b*(G b)^k
        rw [hF a b eq,hG a b eq]
    have hLocal := hW _ D
    have E : (∫ p,reflectedPair β G p ^ k*(W p*reflectedPair β F p) ∂μ) =
        ∫ p,W p*reflectedPair β (fun s=>F s*G s^k) p ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p=>by simp only [reflectedPair,mul_pow]; ring
    rw [E]
    exact hLocal
  change 0≤∫ p,(W p*Real.exp (reflectedPair β G p))*reflectedPair β F p ∂μ
  have E : (∫ p,(W p*Real.exp (reflectedPair β G p))*reflectedPair β F p ∂μ) =
      ∫ p,Real.exp (reflectedPair β G p)*(W p*reflectedPair β F p) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p=>by ring
  rw [E]
  exact e

/-- Finite-rank positive reflected interactions of any number of exact
cylinder probes preserve the original reflection square. -/
theorem r102_half_positive_finite_rank {n : ℕ} {β : ℝ}
    {μ : Measure (History n)} [IsFiniteMeasure μ] {S : Finset ℝ}
    {W : History n→ℝ} (tW : Tame W) (hW : CylinderHalfPositive β μ S W)
    {ι : Type*} (s : Finset ι) (G : ι→(ℝ→Cube n)→ℝ)
    (hG : ∀ j,DependsAt S (G j)) :
    Tame (fun p=>W p*Real.exp (∑ j∈s,reflectedPair β (G j) p)) ∧
      CylinderHalfPositive β μ S (fun p=>W p*Real.exp (∑ j∈s,reflectedPair β (G j) p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro tW hW
  | @insert j s hj ih =>
    have e := r102_half_positive_exp_rankone ih.1 ih.2 (hG j)
    have E : (fun p : History n=>W p*Real.exp (∑ k∈insert j s,reflectedPair β (G k) p)) =
        fun p=>(W p*Real.exp (∑ k∈s,reflectedPair β (G k) p))*Real.exp (reflectedPair β (G j) p) := by
      funext p
      rw [Finset.sum_insert hj,Real.exp_add]
      ring
    rw [E]
    exact e

/-- Original unmarked normalization and trace square, before inserting
any physical oscillator calendar. -/
theorem r102_original_base_half_positive {n : ℕ} {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (g : Sample n) {S : Finset ℝ} (hs : ∀ t∈S,t∈Icc 0 (β/2)) :
    CylinderHalfPositive β (gibbsLoops (energy g) Γ β) S (fun _=>1) := by
  intro F hF
  simpa only [one_mul] using finite_reflection (energy g) hg hb hs hF

/-- Transfer the verified finite-cylinder squares to the actual normalized
marked Gibbs probability once a uniformly bounded, reflection-compatible
calendar approximation of this literal mark is supplied. This statement
isolates that remaining continuum-calendar input without a Fock premise. -/
theorem r102_original_marked_reflection_of_calendar_limit {n : ℕ} {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (K : Kern) (g : Sample n) {S : Finset ℝ}
    {F : (ℝ→Cube n)→ℝ} (hF : DependsAt S F)
    (W : ℕ→History n→ℝ) (tW : ∀ k,Tame (W k))
    (sqW : ∀ k,CylinderHalfPositive β (gibbsLoops (energy g) Γ β) S (W k))
    {M : ℝ} (bW : ∀ k p,|W k p|≤M)
    (lim : ∀ᵐ p ∂gibbsLoops (energy g) Γ β,
      Tendsto (fun k=>W k p) atTop (𝓝 (Real.exp (localMark β K p)))) :
    0≤∫ p,reflectedPair β F p ∂tiltedPathLaw Γ β K g := by
  let ν := gibbsLoops (energy g) Γ β
  have : IsProbabilityMeasure ν := gibbs_probability (energy g) hg hb.le
  let A := reflectedPair β F
  obtain ⟨mA,bA,ba⟩ := reflected_tame hF β
  have hLim : Tendsto (fun k=>∫ p,W k p*A p ∂ν) atTop
      (𝓝 (∫ p,Real.exp (localMark β K p)*A p ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>M*bA)
    · exact Eventually.of_forall fun k=>((tW k).1.mul mA).aestronglyMeasurable
    · exact Eventually.of_forall fun k=>Eventually.of_forall fun p=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (bW k p) (ba p) (abs_nonneg _) ((abs_nonneg _).trans (bW k p))
    · exact integrable_const _
    · exact lim.mono fun p hp=>hp.mul_const (A p)
  have hNonneg : 0≤∫ p,Real.exp (localMark β K p)*A p ∂ν :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hLim (Eventually.of_forall fun k=>sqW k F hF)
  rw [r102_marked_law_from_original_gibbs hg hb K g,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      ((local_tilt_tame β K n).1.exp.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  exact mul_nonneg ENNReal.toReal_nonneg hNonneg

#print axioms SK.r102_half_positive_exp_rankone
#print axioms SK.r102_half_positive_finite_rank
#print axioms SK.r102_original_base_half_positive
#print axioms SK.r102_original_marked_reflection_of_calendar_limit
end SK
