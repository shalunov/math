module

public import OccupationTransport
public import TransferBounds
public import Paper3.PotentialLoops

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Paper3.UnfrozenUpper

/-- The actual Pass4 path sector with all active jump clocks in C.
    Padded unused clocks, including the static code, are ignored. -/
def kept (C : Set ℝ) : Set Paper3.Loop :=
  {ω | ∀ j : ℕ, j < 2*ω.2.1 → ω.2.2 j ∈ C}

theorem kept_meas {C : Set ℝ} (hC : MeasurableSet C) : MeasurableSet (kept C) := by
  have he : kept C =
      ⋂ j : ℕ, {ω : Paper3.Loop | ¬j<2*ω.2.1} ∪ {ω : Paper3.Loop | ω.2.2 j ∈ C} := by
    ext ω
    simp [kept, not_or, imp_iff_not_or]
  rw [he]
  apply MeasurableSet.iInter
  intro j
  have hj : MeasurableSet {k : ℕ | ¬j<2*k} := (Set.to_countable _).measurableSet
  exact (hj.preimage measurable_snd.fst).union
    (hC.preimage (show Measurable (fun ω : Paper3.Loop => ω.2.2 j) from measurable_snd.snd.eval))

theorem encode_kept (C : Set ℝ) (k : ℕ) (b : Bool) :
    Paper3.encode k b ⁻¹' kept C = univ.pi (fun _ : Fin (2*k) => C) := by
  ext u
  change (∀ j : ℕ, j<2*k → (Paper3.encode k b u).2.2 j ∈ C) ↔ _
  rw [Set.mem_univ_pi]
  constructor
  · intro h i
    simpa [Paper3.encode,i.isLt] using h i i.isLt
  · intro h j hj
    simpa [Paper3.encode,hj] using h ⟨j,hj⟩

theorem keptCube {C : Set ℝ} (hC : MeasurableSet C) {L : ℝ}
    (hCL : C ⊆ Icc 0 L) (k : ℕ) (b : Bool) :
    (Paper3.cube L k).restrict (Paper3.encode k b ⁻¹' kept C) =
      Measure.pi (fun _ : Fin (2*k) => volume.restrict C) := by
  rw [encode_kept, Paper3.cube, Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [Measure.restrict_restrict hC, inter_eq_left.mpr hCL]

/-- Duration of a chosen sign on the kept time set, on actual loop codes. -/
def occ (C : Set ℝ) (s : Bool) (ω : Paper3.Loop) : ℝ :=
  ∫ t in C, (if Paper3.value ω t = s then (1:ℝ) else 0)

theorem occ_meas (C : Set ℝ) (s : Bool) : Measurable (occ C s) := by
  have h : Measurable (fun z : Paper3.Loop × ℝ =>
      if Paper3.value z.1 z.2 = s then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun Paper3.measurable_value measurable_const)
      measurable_const measurable_const
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict C)).measurable

theorem keptCube_lreward {L : ℝ} (hL : 0 ≤ L) {C : Set ℝ}
    (hC : MeasurableSet C) (hCL : C ⊆ Icc 0 L) (k : ℕ) (b s : Bool)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω in kept C, g (occ C s ω) ∂(Paper3.cube L k).map (Paper3.encode k b)) =
      ∫⁻ ω, g (occ (Icc 0 (volume.real C)) s ω)
        ∂(Paper3.cube (volume.real C) k).map (Paper3.encode k b) := by
  have hm (C : Set ℝ) : Measurable (fun ω => g (occ C s ω)) := hg.comp (occ_meas _ _)
  rw [Measure.restrict_map (Paper3.encode_meas k b) (kept_meas hC), keptCube hC hCL,
    lintegral_map (hm C) (Paper3.encode_meas k b),
    lintegral_map (hm _) (Paper3.encode_meas k b)]
  let a := clock (volume.restrict C)
  let ell := volume.real C
  let f : (Fin (2*k) → ℝ) → ℝ≥0∞ := fun u =>
    g (occ (Icc 0 ell) s (Paper3.encode k b u))
  have hf : Measurable f := (hg.comp (occ_meas _ _)).comp (Paper3.encode_meas k b)
  have hp : MeasurePreserving (fun (u : Fin (2*k) → ℝ) => a ∘ u)
      (Measure.pi (fun _ : Fin (2*k) => volume.restrict C)) (Paper3.cube ell k) :=
    keepClockProduct hL hC hCL _
  change _ = ∫⁻ u, f u ∂Paper3.cube ell k
  rw [← hp.map_eq, lintegral_map hf hp.measurable]
  apply lintegral_congr
  intro u
  unfold occ
  exact congrArg g (keep_occupation hL hC hCL k b u s)

/-- No-deleted-jump transport through the original full even-count bare
    measure, not a normalized proxy and not an assumed count law. -/
theorem kept_bare_lreward {L Γ : ℝ} (hL : 0 ≤ L) {C : Set ℝ}
    (hC : MeasurableSet C) (hCL : C ⊆ Icc 0 L) (s : Bool)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω in kept C, g (occ C s ω) ∂Paper3.bare L Γ) =
      ∫⁻ ω, g (occ (Icc 0 (volume.real C)) s ω) ∂Paper3.bare (volume.real C) Γ := by
  unfold Paper3.bare
  rw [Measure.restrict_sum _ (kept_meas hC), lintegral_sum_measure, lintegral_sum_measure]
  apply tsum_congr
  intro k
  simp only [Measure.restrict_smul, Measure.restrict_add, lintegral_smul_measure, lintegral_add_measure]
  rw [keptCube_lreward hL hC hCL k false s g hg,
    keptCube_lreward hL hC hCL k true s g hg]

theorem kept_bare_reward {L Γ : ℝ} (hL : 0 ≤ L) {C : Set ℝ}
    (hC : MeasurableSet C) (hCL : C ⊆ Icc 0 L) (s : Bool)
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ ω in kept C, g (occ C s ω) ∂Paper3.bare L Γ) =
      ∫ ω, g (occ (Icc 0 (volume.real C)) s ω) ∂Paper3.bare (volume.real C) Γ := by
  have hm (C : Set ℝ) : Measurable (fun ω => g (occ C s ω)) := hg.comp (occ_meas _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω => hg0 _))
      (hm C).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun ω => hg0 _))
      (hm _).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (kept_bare_lreward hL hC hCL s
    (fun x => ENNReal.ofReal (g x)) hg.ennreal_ofReal)

def tilt (q : ℝ) (s : Bool) (x : Paper3.Spin 1) :=
  if x 0 = s then -q else 0

/-- The original one-spin Feynman–Kac identity under the constant
    linear occupation penalty and either fixed sign. -/
theorem linear_fk {ell Γ : ℝ} (hell : 0 ≤ ell) (hΓ : 0 ≤ Γ) (q : ℝ) (s : Bool) :
    (∫ ω, Real.exp (-q*occ (Icc 0 ell) s ω) ∂Paper3.bare ell Γ) =
      Paper3.Cut.partition ell Γ (tilt q s) := by
  have hp : MeasurePreserving (fun ω : Fin 1 → Paper3.Loop => ω 0)
      (Paper3.bareN 1 ell Γ) (Paper3.bare ell Γ) :=
    measurePreserving_funUnique (Paper3.bare ell Γ) (Fin 1)
  rw [Paper3.Cut.fk _ hell hΓ, ← hp.map_eq]
  have hf : Measurable (fun ω => Real.exp (-q*occ (Icc 0 ell) s ω)) :=
    (measurable_const.mul (occ_meas _ _)).exp
  rw [integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with ω
  congr 1
  unfold Paper3.Cut.actionV occ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  simp [tilt, Paper3.state, mul_ite]
  rfl

/-- Exact no-deleted-jump linear partition, with correct normalization
    for each of the two signs under the original bare loop law. -/
theorem noDeletion_linear_fk {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    {C : Set ℝ} (hC : MeasurableSet C) (hCL : C ⊆ Icc 0 L) (q : ℝ) (s : Bool) :
    (∫ ω in kept C, Real.exp (-q*occ C s ω) ∂Paper3.bare L Γ) =
      Paper3.Cut.partition (volume.real C) Γ (tilt q s) := by
  rw [kept_bare_reward hL hC hCL s (fun x => Real.exp (-q*x))
    (measurable_const.mul measurable_id).exp (fun _=>Real.exp_nonneg _)]
  exact linear_fk measureReal_nonneg hΓ q s

theorem occ_nonneg (C : Set ℝ) (s : Bool) (ω : Paper3.Loop) : 0 ≤ occ C s ω := by
  exact integral_nonneg (fun _ => by split <;> positivity)

theorem occ_sum {L : ℝ} {C : Set ℝ} (hCL : C ⊆ Icc 0 L) (ω : Paper3.Loop) :
    occ C false ω + occ C true ω = volume.real C := by
  haveI : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
  have hi (s : Bool) : Integrable (fun t => if Paper3.value ω t=s then (1:ℝ) else 0)
      (volume.restrict C) := by
    apply Integrable.of_bound (C:=1)
    · have h := Paper3.measurable_value.comp
        (measurable_const.prodMk measurable_id : Measurable (fun t : ℝ => (ω,t)))
      exact (Measurable.ite (measurableSet_eq_fun h measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by split <;> simp
  unfold occ
  rw [← integral_add (hi false) (hi true)]
  convert (integral_const (μ:=volume.restrict C) (1:ℝ)) using 2
  · funext t; cases Paper3.value ω t <;> simp
  · simp [Measure.real]

def occFold (C : Set ℝ) (ω : Paper3.Loop) := min (occ C false ω) (occ C true ω)

theorem occFold_bounds {L : ℝ} {C : Set ℝ} (hCL : C ⊆ Icc 0 L) (ω : Paper3.Loop) :
    0 ≤ occFold C ω ∧ occFold C ω ≤ volume.real C/2 := by
  refine ⟨le_min (occ_nonneg _ _ _) (occ_nonneg _ _ _), ?_⟩
  unfold occFold
  nlinarith [occ_sum hCL ω, min_le_left (occ C false ω) (occ C true ω),
    min_le_right (occ C false ω) (occ C true ω)]

/-- Exact original no-deleted-jump upper envelope for the folded
    quadratic occupation cost. Each orientation is its physical
    normalized, one-spin Feynman–Kac partition. -/
theorem noDeletion_quadratic_envelope {L Γ gamma delta : ℝ}
    (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (hgamma : 0 ≤ gamma) (hd : 0 ≤ delta) (hd' : delta ≤ 1)
    {C : Set ℝ} (hC : MeasurableSet C) (hCL : C ⊆ Icc 0 L) :
    let ell := volume.real C
    let k := gamma*(1-delta)*ell
    (∫ ω in kept C, Real.exp (-gamma*occFold C ω*(ell-occFold C ω)) ∂Paper3.bare L Γ) ≤
      Paper3.Cut.partition ell Γ (tilt k false) +
      Paper3.Cut.partition ell Γ (tilt k true) +
      Real.cosh (L*Γ)*Real.exp (-gamma*delta*ell^2/2) := by
  let ell := volume.real C
  let k := gamma*(1-delta)*ell
  let z := Real.exp (-gamma*delta*ell^2/2)
  let μ := (Paper3.bare L Γ).restrict (kept C)
  have hell : 0 ≤ ell := measureReal_nonneg
  have hk : 0 ≤ k := by dsimp [k]; positivity
  haveI : IsFiniteMeasure (Paper3.bare L Γ) :=
    ⟨by rw [Paper3.bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure μ := inferInstance
  let F : Paper3.Loop → ℝ := fun ω => Real.exp (-gamma*occFold C ω*(ell-occFold C ω))
  let R (s : Bool) : Paper3.Loop → ℝ := fun ω => Real.exp (-k*occ C s ω)
  have hx (ω : Paper3.Loop) : F ω ≤ R false ω + R true ω + z := by
    obtain ⟨hx0,hxh⟩ := occFold_bounds hCL ω
    rcases le_or_gt (occFold C ω) (delta*ell) with hn|hf
    · have h := smallFoldedCost hx0 hgamma hn
      have h' := unfoldCost (a:=occ C false ω) (b:=occ C true ω) (k:=k)
      dsimp [F,R,z,occFold,k] at h h' ⊢
      linarith [Real.exp_nonneg (-gamma*delta*ell^2/2)]
    · have h := largeFoldedCost hell hd hgamma hf.le hxh
      dsimp [F,R,z] at h ⊢
      linarith [Real.exp_nonneg (-k*occ C false ω), Real.exp_nonneg (-k*occ C true ω)]
  have hF : Integrable F μ := by
    have hFold : Measurable (occFold C) := (occ_meas _ _).min (occ_meas _ _)
    apply Integrable.of_bound (C:=1)
    · exact ((measurable_const.mul hFold).mul (measurable_const.sub hFold)).exp.aestronglyMeasurable
    · apply Eventually.of_forall
      intro ω
      have hb := occFold_bounds hCL ω
      simp only [F, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      have hdiff : 0 ≤ ell-occFold C ω := by linarith [hb.2]
      nlinarith [mul_nonneg (mul_nonneg hgamma hb.1) hdiff]
  have hR (s : Bool) : Integrable (R s) μ := by
    apply Integrable.of_bound (C:=1)
    · exact (measurable_const.mul (occ_meas _ _)).exp.aestronglyMeasurable
    · apply Eventually.of_forall
      intro ω
      simp only [R,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      nlinarith [mul_nonneg hk (occ_nonneg C s ω)]
  change (∫ ω, F ω ∂μ) ≤ _
  have hi := integral_mono hF ((hR false).add (hR true) |>.add (integrable_const z)) hx
  rw [integral_add' ((hR false).add (hR true)) (integrable_const z),
    integral_add' (hR false) (hR true), integral_const, smul_eq_mul] at hi
  have hrf (s : Bool) : (∫ ω, R s ω ∂μ) = Paper3.Cut.partition ell Γ (tilt k s) :=
    noDeletion_linear_fk hL hΓ hC hCL k s
  rw [hrf false,hrf true] at hi
  refine hi.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) _)
  change μ.real univ ≤ _
  have hh := Measure.restrict_le_self (μ:=Paper3.bare L Γ) (s:=kept C) univ
  have hi := ENNReal.toReal_mono (measure_ne_top (Paper3.bare L Γ) univ) hh
  change μ.real univ ≤ (Paper3.bare L Γ).real univ at hi
  simpa [Measure.real,Paper3.bare_mass hL hΓ,ENNReal.toReal_ofReal (Real.cosh_pos _).le] using hi

end Paper3.UnfrozenUpper
