module
public import SKGridContact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

variable {F : Kern → ℝ}

def MomentFloor (Γ β : ℝ) (K : Kern) :=
  ∀ x : ℝ, x < ‖K‖^2 → ∀ᶠ n in atTop, x < diagonalMoment Γ β n

theorem moment_sandwich (u : UpperProbes hg hb K) (b : MomentFloor Γ β K) :
    Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖K‖^2)) := by
  apply grid_exhaustion (N := id) hg hb tendsto_id
  intro φ hp ρ l
  have hl : GridLimit hg hb ρ := ⟨φ,hp.tendsto_atTop,l⟩
  have q := norm_passage hp.tendsto_atTop l
  have a : (∫ z, unitMoment Γ hb z ∂(ρ : Measure _)) ≤ ‖K‖^2 := by
    refine (integral_mono_ae (unit_integrable hl) (integrable_const (‖K‖^2)) ?_).trans_eq (by simp)
    filter_upwards [grid_good hl,probe_distance u hl] with z hz d
    exact sub_nonneg.mp ((sq_nonneg _).trans (d hz))
  have e : (∫ z, unitMoment Γ hb z ∂(ρ : Measure _)) = ‖K‖^2 := by
    refine a.eq_or_lt.resolve_right fun r => ?_
    obtain ⟨x,hx,hy⟩ := exists_between r
    obtain ⟨k,j,w⟩ := ((q.eventually (gt_mem_nhds hx)).and
      (hp.tendsto_atTop.eventually (b x hy))).exists
    exact lt_asymm j w
  rw [e] at q
  exact q

def meanSquareBlock (Γ β : ℝ) (K : Kern) (n : ℕ) :=
  ∫ g : Sample n, (∫ p, ‖Qblock β p - K‖^2 ∂gibbsLoops (energy g) Γ β) ∂disorder n

theorem distance_form (β : ℝ) (p : History n) (K : Kern) {f : ℝ × ℝ → ℝ}
    (e : f =ᵐ[clock2] K) :
    ‖Qblock β p - K‖^2 = ∫ y, (crossQ β p p y - f y)^2 ∂clock2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Qblock β p) K,(cross_mem β p p).coeFn_toLp,e] with y a b c
  rw [Real.inner_apply,a,Pi.sub_apply,Qblock,Rblock,b,c,sq]

theorem distance_cap {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) :
    ‖(x-y)^2‖ ≤ 4 := by
  rw [norm_pow,Real.norm_eq_abs]
  have q := (abs_sub x y).trans (add_le_add a b)
  nlinarith [abs_nonneg (x-y)]

theorem block_fubini (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (hf : Continuous f)
    (b : ∀ᵐ y ∂clock2, |f y| ≤ 1) (e : f =ᵐ[clock2] K) :
    meanSquareBlock Γ β K n =
      ∫ y, (∫ p, (crossQ β p p y-f y)^2 ∂annealed n Γ β) ∂clock2 := by
  have := annealed_prob hg hb.le n
  have a : Integrable (Function.uncurry (fun p y => (crossQ β p p y-f y)^2))
      ((annealed n Γ β).prod clock2) := by
    apply Integrable.of_bound (((cross_joint n β).sub
      (hf.measurable.comp measurable_snd)).pow_const 2).aestronglyMeasurable 4
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae b] with x hx
    exact distance_cap (cross_cap ..) hx
  rw [← integral_integral_swap a,annealed_integral hg hb.le
    (f := fun p => ∫ y, (crossQ β p p y-f y)^2 ∂clock2) a.integral_prod_left]
  simp_rw [meanSquareBlock, distance_form β _ K e]

theorem strong_center (h : PhysicalCenter hg hb K) :
    Tendsto (meanSquareBlock Γ β K) atTop (𝓝 0) := by
  obtain ⟨ρ,hr,_⟩ := grid_compact hg hb id tendsto_id
  obtain ⟨z,hz,e⟩ := ((grid_good hr).and (h ρ hr)).exists
  have b := unit_bound hg hz
  have c := unit_cont hg hb z
  have hp (n : ℕ) := annealed_prob hg hb.le n
  apply grid_exhaustion (N := id) hg hb tendsto_id
  intro φ hφ μ l
  have hl : GridLimit hg hb μ := ⟨φ,hφ.tendsto_atTop,l⟩
  let f := unitProfile Γ hb z
  have zero : (∫ _ : ℝ × ℝ, (0:ℝ) ∂clock2) = 0 := by simp
  rw [← zero]
  simp_rw [block_fubini hg hb _ c b e]
  apply tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ))
  · intro k
    exact (((cross_joint _ β).sub (c.measurable.comp measurable_snd)).pow_const 2).stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards [b] with y hy
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := annealed (φ k) Γ β)
        (f := fun p => (crossQ β p p y-f y)^2)
        (Eventually.of_forall fun _ => distance_cap (cross_cap ..) hy)
  filter_upwards [ae_clock,b] with y hy hc
  have a := joint_tests (fun _ : Unit => β*y.1) (fun _ => β*y.2) hφ.tendsto_atTop l
    (fun _ => clock_duration hb hy.1) (fun _ => clock_duration hb hy.2)
    (((continuous_apply ()).sub (continuous_const (y := f y))).pow 2)
  have j : (∫ w, (unitProfile Γ hb w y-f y)^2 ∂(μ : Measure _)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h μ hl] with w hw
    have d : unitProfile Γ hb w y = f y := square_ext (unit_cont hg hb w) c (hw.trans e.symm) hy
    rw [d,sub_self];norm_num
  rw [← j]
  refine a.congr fun k => ?_
  symm
  exact annealed_integral hg hb.le (f := fun p => (crossQ β p p y-f y)^2)
    (Integrable.of_bound (((Q_meas _ _ _).sub measurable_const).pow_const 2).aestronglyMeasurable 4
      (Eventually.of_forall fun _ => distance_cap (cross_cap ..) hc))


theorem pressure_to_response (hg : 0 ≤ Γ) (h : CorrectedLimit Γ β F)
    (a : ProbeContacts hb F K) (b : MomentFloor Γ β K) :
    PhysicalCenter hg hb K ∧ Tendsto (meanSquareBlock Γ β K) atTop (𝓝 0) ∧
    ∃ c ν, FixedLag hg hb c ∧ NormalLag β c ∧
      (fun y : ℝ × ℝ => c |β*y.1-β*y.2|) =ᵐ[clock2] K ∧ SpectralLimit β c ν ∧
      c 0 = 1 ∧ c β = 1 ∧ (∀ t ∈ Icc 0 β, c (β-t) = c t) ∧
      (∀ t ∈ Icc 0 β, (c t : ℂ) = ∫ x, Micro.kms β t x ∂(ν : Measure ℝ)) ∧
      (Integrable (fun x => x^2) (ν : Measure ℝ) ∧ (∫ x, x^2 ∂(ν : Measure ℝ)) ≤ 4*Γ^2) ∧
      (∀ t ∈ Icc 0 β, Tendsto (fun n => ∫ g : Sample n, (∫ p, (Q p 0 t-c t)^2
        ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop (𝓝 0)) ∧
      ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ pos : ∀ k, 0 < N k,
        (∀ t ∈ Icc 0 β, NearReal (fun k => bondLaw (N k))
          (fun k J => thermalLag β (bondSpectrum (pos k) Γ β J) t) (c t)) ∧
        WeakInProb (fun k => bondLaw (N k)) (fun k => bondSpectrum (pos k) Γ β) ν ∧
        Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  have s := contact_secants hg h a
  have m := moment_sandwich (probe_passage hg hb (probe_suppression hg s)) b
  have d := pressure_selects hg s m
  exact ⟨d,strong_center d,unmarked_response hg s m⟩

-- REPORTS
end SK
end
end
#check SK.moment_sandwich
#print axioms SK.moment_sandwich
#check SK.distance_form
#print axioms SK.distance_form
#check SK.distance_cap
#print axioms SK.distance_cap
#check SK.block_fubini
#print axioms SK.block_fubini
#check SK.strong_center
#print axioms SK.strong_center
#check SK.pressure_to_response
#print axioms SK.pressure_to_response
