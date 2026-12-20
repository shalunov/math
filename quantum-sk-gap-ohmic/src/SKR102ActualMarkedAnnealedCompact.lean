module

public import SKR102MarkedPhaseCompactCore
public import SKR102CorrectedPhaseOptimizerIdentification
public import SKCloneRetainedStatic

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace SK

def r102OriginalAnnealedPhase {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (a : ℝ) (X : Kern)
    (n : ℕ) : Measure (History n) :=
  (r102OriginalPhaseKernel hg hb a X) ∘ₘ disorder n

instance r102_original_annealed_phase_probability {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (a : ℝ)
    (X : Kern) (n : ℕ) : IsProbabilityMeasure (r102OriginalAnnealedPhase hg hb a X n) := by
  unfold r102OriginalAnnealedPhase
  infer_instance

def r102OriginalAnnealedPair {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (a : ℝ) (X : Kern)
    (n : ℕ) (v : ℝ×ℝ) : ℝ :=
  ∫ p,Q p (β*v.1) (β*v.2) ∂r102OriginalAnnealedPhase hg hb a X n

theorem r102_original_annealed_pair_disintegration {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X : Kern) (n : ℕ) (v : ℝ×ℝ) :
    r102OriginalAnnealedPair hg hb a X n v =
      ∫ g,r102MarkedPhasePairMean Γ β a X g (β*v.1) (β*v.2) ∂disorder n := by
  exact clone_integral_markov_comp (disorder n) (r102OriginalPhaseKernel hg hb a X)
    ⟨Q_meas n _ _,1,fun p=>Q_cap p _ _⟩

theorem r102_original_annealed_pair_bound {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X : Kern) (n : ℕ) (v : ℝ×ℝ) :
    |r102OriginalAnnealedPair hg hb a X n v|≤1 := by
  rw [r102OriginalAnnealedPair,←Real.norm_eq_abs]
  have z := norm_integral_le_of_norm_le_const (μ:=r102OriginalAnnealedPhase hg hb a X n)
    (f:=fun p=>Q p (β*v.1) (β*v.2)) (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs];exact Q_cap p _ _))
  simpa only [probReal_univ,mul_one] using z

private theorem r102_annealed_pair_tame {Γ β a : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (X : Kern)
    (s t : ℝ) :
    Tame (fun g : Sample n=>r102MarkedPhasePairMean Γ β a X g s t) :=
  ⟨((Q_meas n s t).stronglyMeasurable.integral_kernel
    (κ:=r102OriginalPhaseKernel hg hb a X)).measurable,1,
    fun g=>r102_marked_phase_pair_mean_bound hg hb X g s t⟩

/-- Normalized annealed oscillator/corrected pair reads inherit the
same quantitative modulus: first the size goes to infinity at fixed
mark and fixed positive beta, independently of the disorder. -/
theorem r102_original_annealed_pair_modulus {Γ β a : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) {r : ℝ} (hr : 0<r) :
    ∃ δ>0,∀ {n : ℕ}, 0<n → ∀ {s t : ℝ×ℝ},
      s.1∈Icc (0:ℝ) 1 → s.2∈Icc (0:ℝ) 1 → t.1∈Icc (0:ℝ) 1 → t.2∈Icc (0:ℝ) 1 →
      |s.1-t.1|≤δ → |s.2-t.2|≤δ →
      |r102OriginalAnnealedPair hg hb a X n s-r102OriginalAnnealedPair hg hb a X n t|≤
        4*r+4*Real.exp (1-(n:ℝ)) := by
  obtain ⟨d,hd,hmean⟩ := r102_marked_phase_actual_two_time_modulus (a:=a) hg hb X hr
  refine ⟨d/β,div_pos hd hb,?_⟩
  intro n hn s t h1 h2 h3 h4 hst hst'
  have sc (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : β*x∈Icc (0:ℝ) β :=
    ⟨mul_nonneg hb.le hx.1,mul_le_of_le_one_right hb.le hx.2⟩
  have st (x y : ℝ) (hxy : |x-y|≤d/β) : |β*x-β*y|≤d := by
    rw [←mul_sub,abs_mul,abs_of_pos hb,mul_comm]
    exact (le_div_iff₀ hb).mp hxy
  rw [r102_original_annealed_pair_disintegration,r102_original_annealed_pair_disintegration,
    ←integral_sub (tame_int (r102_annealed_pair_tame hg hb X (β*s.1) (β*s.2)))
      (tame_int (r102_annealed_pair_tame hg hb X (β*t.1) (β*t.2))),←Real.norm_eq_abs]
  have e := norm_integral_le_of_norm_le_const (μ:=disorder n)
    (f:=fun g=>r102MarkedPhasePairMean Γ β a X g (β*s.1) (β*s.2) -
      r102MarkedPhasePairMean Γ β a X g (β*t.1) (β*t.2))
    (ae_of_all _ (fun g=>by
      rw [Real.norm_eq_abs]
      exact hmean hn g (sc _ h1) (sc _ h2) (sc _ h3) (sc _ h4) (st _ _ hst) (st _ _ hst')))
  simpa only [probReal_univ,mul_one] using e

abbrev R102ClosedUnit := Icc (0:ℝ) 1
abbrev R102ClosedPair := R102ClosedUnit×R102ClosedUnit

def r102ClosedPairLinear (v : R102ClosedPair) : ℝ×ℝ := (v.1.val,v.2.val)

/-- Actual normalized marked and corrected zero-endpoint reads,
on the closed two-clock square, have a continuous uniform
subsequential limit. No selection is inferred by replacing K by zero. -/
theorem r102_original_annealed_square_compact {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X : Kern) :
    ∃ φ : ℕ→ℕ,Tendsto φ atTop atTop ∧ ∃ H : C(R102ClosedPair,ℝ),
      TendstoUniformly
        (fun k v=>r102OriginalAnnealedPair hg hb a X (φ k) (r102ClosedPairLinear v)) H atTop := by
  let _ : CompactSpace R102ClosedUnit := isCompact_iff_compactSpace.mp isCompact_Icc
  refine r102_asymptotic_uniform_compact (fun n (v : R102ClosedPair)=>
    r102OriginalAnnealedPair hg hb a X n (r102ClosedPairLinear v)) ?_ ?_
  · intro n x
    exact r102_original_annealed_pair_bound hg hb a X n _
  · intro ε hε
    let r := ε/8
    have hr : 0<r := by positivity
    obtain ⟨δ,hδ,hmod⟩ := r102_original_annealed_pair_modulus (a:=a) hg hb X hr
    have hd : Tendsto (fun n : ℕ=>4*Real.exp (1-(n:ℝ))) atTop (𝓝 0) := by
      have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      have ee : Tendsto (fun n : ℕ=>(4*Real.exp 1)*Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def,mul_zero] using e.const_mul (4*Real.exp 1)
      exact ee.congr (fun n=>by rw [mul_assoc,←Real.exp_add,sub_eq_add_neg])
    refine ⟨δ,hδ,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ),hd.eventually (gt_mem_nhds (half_pos hε))]
      with n hn hεn
    intro x y hxy
    have hxy' : |x.1.val-y.1.val|<δ ∧ |x.2.val-y.2.val|<δ := by
      simpa only [Prod.dist_eq,max_lt_iff,Subtype.dist_eq,Real.dist_eq] using hxy
    have h := hmod hn (s:=r102ClosedPairLinear x) (t:=r102ClosedPairLinear y)
      x.1.property x.2.property y.1.property y.2.property hxy'.1.le hxy'.2.le
    change _ ≤ ε
    exact h.trans (by dsimp [r]; linarith only [hεn])

private theorem r102_original_finish_meas (n : ℕ) :
    MeasurableSet {p : History n | finish p.start p.count p.tape=p.start} := by
  apply measurableSet_eq_fun
  · exact histories (fun x k=>jump_meas x k)
  · exact histories (fun _ _=>measurable_const)

private theorem r102_original_finish_ae {n : ℕ} (d : Cube n→ℝ) (Γ β : ℝ) :
    ∀ᵐ p ∂gibbsLoops d Γ β,finish p.start p.count p.tape=p.start := by
  unfold gibbsLoops
  apply Measure.ae_smul_measure
  unfold loopMass fromStart
  rw [Measure.ae_sum_iff]
  intro x
  rw [Measure.ae_sum_iff]
  intro k
  unfold batch
  rw [ae_map_iff (measurable_record x k).aemeasurable (r102_original_finish_meas n),
    ae_withDensity_iff (closed_meas d Γ β x k)]
  exact Eventually.of_forall (fun w hw=>by
    change finish x k w=x
    by_contra hn
    unfold closedWeight at hw
    simp [hn] at hw)

theorem r102_original_marked_exact_seam {Γ β a : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) (g : Sample n) :
    ∀ᵐ p ∂clonePanelMarked Γ β a X g,spinPath p 0=spinPath p β := by
  have h := clone_panel_marked_domination hg hb a X g
  apply ae_mono h
  apply Measure.ae_smul_measure
  filter_upwards [original_valid_tapes_ae (energy g) Γ β,r102_original_finish_ae (energy g) Γ β]
    with p hp hf
  change pathAt 0 p.start p.count p.tape=pathAt β p.start p.count p.tape
  rw [path_initial hp le_rfl,path_final hp le_rfl,hf]

#print axioms SK.r102_original_annealed_pair_modulus
#print axioms SK.r102_original_annealed_square_compact
#print axioms SK.r102_original_marked_exact_seam
end SK

