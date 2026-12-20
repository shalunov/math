module
public import SKGReading

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKGWeights


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 240000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
variable {Y : GramPoint → ℝ}
abbrev GDraw (d : ℕ) := GRow d × ℝ
def gBase (ω : ProbabilityMeasure GramPoint) (Γ β : ℝ) (d : ℕ) : Measure (GRow d) :=
  (iidPaths ω.toMeasure d).prod (iidPaths (freeLoops 1 Γ β) d)

def gWeight (hb : 0 < β) (Y : GramPoint → ℝ) (z : GDraw d) :=
  Real.exp (gTotal β Y z.1 + gDev hb z.1 * z.2)
def gMass (hb : 0 < β) (Y : GramPoint → ℝ) (x : GRow d) :=
  ∏ i, Real.exp (siteExponent hb (x.1 i).2 (gramRadius (x.1 i)) (Y (x.1 i)) (x.2 i))

theorem g_inner {s t : P → Kern} (h : Measurable s) (q : Measurable t) :
    Measurable fun p => inner ℝ (s p) (t p) :=
  (show Continuous (fun z : Kern × Kern => inner ℝ z.1 z.2) from continuous_fst.inner continuous_snd).measurable.comp (h.prodMk q)

theorem g_var_meas (hb : 0 < β) (d : ℕ) : Measurable (gRowVariance (d:=d) hb) := by
  apply Finset.measurable_fun_sum
  intro i _
  have q : Measurable (fun x : GRow d => Qblock β (x.2 i)) :=
    (clone_panel_full_meas β i i).comp measurable_snd
  apply measurable_const.mul
  refine g_inner ?_ q
  unfold gramRadius
  fun_prop

theorem g_total_meas (d : ℕ) {Y : T → GramPoint → ℝ} (β : ℝ)
    (m : Measurable (Function.uncurry Y)) :
    Measurable (fun z : T × GRow d => gTotal β (Y z.1) z.2) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (m.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst))).mul
    ((mean_tame β (0:Fin 1)).1.comp ((measurable_pi_apply i).comp measurable_snd.snd))

theorem g_weight_meas (hb : 0 < β) (d : ℕ) (m : Measurable Y) : Measurable (gWeight (d:=d) hb Y) := by
  apply Measurable.exp
  apply Measurable.add _ (((g_var_meas hb d).sqrt.comp measurable_fst).mul measurable_snd)
  exact Finset.measurable_fun_sum _ fun i _ =>
    (m.comp ((measurable_pi_apply i).comp measurable_fst.fst)).mul
      ((mean_tame β (0:Fin 1)).1.comp ((measurable_pi_apply i).comp measurable_fst.snd))

theorem g_mark_meas (hb : 0 < β) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Measurable (gMark hb l F) :=
  ((F.continuous.comp (j_gram_cont hb)).measurable.comp measurable_fst).mul
    ((clone_original_site_moment_meas β l (0:Fin 1)).comp measurable_snd)

theorem g_mass_meas (hb : 0 < β) (d : ℕ) (m : Measurable Y) : Measurable (gMass (d:=d) hb Y) := by
  apply Finset.measurable_fun_prod
  intro i _
  simp only [site_exponent]
  have q : Measurable (fun x : GRow d => Qblock β (x.2 i)) :=
    (clone_panel_full_meas β i i).comp measurable_snd
  apply Measurable.exp
  refine (Measurable.mul (m.comp ((measurable_pi_apply i).comp measurable_fst))
    ((mean_tame β (0:Fin 1)).1.comp ((measurable_pi_apply i).comp measurable_snd))).add
      (measurable_const.mul (g_inner ?_ q))
  unfold gramRadius
  fun_prop

theorem g_mass_identity (hb : 0 < β) (Y : GramPoint → ℝ) (x : GRow d)
    (h : ∀ i, admissiblePoint hb (x.1 i)) :
    (∫ z, gWeight hb Y (x,z) ∂gaussianReal 0 1) = gMass hb Y x := by
  have e (t : ℝ) : (∫ z : ℝ, Real.exp (t*z) ∂gaussianReal 0 1) = Real.exp (t^2/2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) t
  simp_rw [gWeight,Real.exp_add,integral_const_mul,e]
  rw [← Real.exp_add,gDev,Real.sq_sqrt (g_var_pos hb x h),gMass,← Real.exp_sum,gTotal,gRowVariance,
    Finset.sum_div,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [site_exponent];ring

theorem g_mass_mean (hg : 0 ≤ Γ) (hb : 0 < β) (Y : GramPoint → ℝ) (x : Fin d → GramPoint) :
    (∫ p, gMass hb Y (x,p) ∂iidPaths (freeLoops 1 Γ β) d) =
      jointWeight d (fun b => cavityW Γ hb b.2 (gramRadius b) (Y b)) x := by
  have := free_prob hg hb 1
  let f := fun i => fun p => Real.exp (siteExponent hb (x i).2 (gramRadius (x i)) (Y (x i)) p)
  exact integral_fintype_prod_eq_prod f

theorem g_mass_mark (hg : 0 ≤ Γ) (hb : 0 < β) (Y : GramPoint → ℝ)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (x : Fin d → GramPoint) :
    (∫ p, gMass hb Y (x,p) * gMark hb l F (x,p) ∂iidPaths (freeLoops 1 Γ β) d) =
      jointWeight d (fun b => cavityW Γ hb b.2 (gramRadius b) (Y b)) x *
        finiteGain Γ hb Y l F x := by
  have := free_prob hg hb 1
  let k := fun i => (Finset.univ.filter fun a => l a = i).card
  let f := fun i => siteExponent hb (x i).2 (gramRadius (x i)) (Y (x i))
  let W := fun i => cavityW Γ hb (x i).2 (gramRadius (x i)) (Y (x i))
  let P := fun i (p : History 1) => Real.exp (f i p)*(timeMean β 0 p)^(k i)
  have r (p : Fin d → History 1) : gMass hb Y (x,p) * gMark hb l F (x,p) =
      F (gramPanel hb x) * ∏ i, P i (p i) := by
    rw [gMark,gMass,mul_left_comm,cloneOriginalSiteMoment,
      ← Finset.prod_fiberwise' Finset.univ l (fun i => timeMean β 0 (p i))]
    simp only [Finset.prod_const,← Finset.prod_mul_distrib]
    rfl
  simp_rw [r]
  rw [integral_const_mul,iidPaths,integral_fintype_prod_eq_prod P,finiteGain,jointWeight,mul_left_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = W i * localPower Γ hb (k i) (x i).2 (gramRadius (x i)) (Y (x i))
  rw [local_power_eval hg]
  exact (mul_div_cancel₀ _ (show W i ≠ 0 from (expo_pos (μ:=freeLoops 1 Γ β)
    (spin_bounded β ((β^2/2) • (x i).2) (gramRadius (x i)) (Y (x i)))).ne')).symm
end SKGWeights

section SKGIntegrate


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
open scoped ProbabilityTheory
variable {Y : GramPoint → ℝ}

theorem g_pi_all {R : P → Prop} (h : ∀ᵐ x ∂μ, R x) (d : ℕ) :
    ∀ᵐ x ∂iidPaths μ d, ∀ i, R (x i) :=
  ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin d => μ) i).quasiMeasurePreserving.ae h

omit [IsProbabilityMeasure μ] in
theorem g_pos_fubini {ν₀ : Measure T} [IsProbabilityMeasure ν₀] {H : P × T → ℝ}
    (m : Measurable H) (v : ∀ x, 0 < H x) (u : Integrable f μ)
    (h : ∀ᵐ x ∂μ, 0 < f x ∧ (∫ y, H (x,y) ∂ν₀) = f x) :
    Integrable H (μ.prod ν₀) := by
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [h] with x a
    exact Integrable.of_integral_ne_zero (a.2.trans_ne a.1.ne')
  · apply u.congr
    filter_upwards [h] with x a
    simp only [Real.norm_eq_abs,abs_of_pos (v _)]
    exact a.2.symm

theorem g_base_prob (hg : 0 ≤ Γ) (hb : 0 < β) (ω : ProbabilityMeasure GramPoint) (d : ℕ) :
    IsProbabilityMeasure (gBase ω Γ β d) := by
  have := free_prob hg hb 1
  unfold gBase; infer_instance

def gOneW (Γ : ℝ) (hb : 0 < β) (Y : GramPoint → ℝ) (b : GramPoint) :=
  cavityW Γ hb b.2 (gramRadius b) (Y b)

theorem g_mass_int (hg : 0 ≤ Γ) (hb : 0 < β) (m : Measurable Y)
    (w : usableWeight ω.toMeasure (gOneW Γ hb Y)) (d : ℕ) :
    Integrable (gMass (d:=d) hb Y) (gBase ω Γ β d) := by
  have := free_prob hg hb 1
  have p := usable_panel w d
  refine g_pos_fubini (g_mass_meas hb d m) (fun _ =>
    Finset.prod_pos fun _ _ => Real.exp_pos _) p.2.1 ?_
  filter_upwards [p.2.2] with x a
  exact ⟨zero_lt_one.trans_le a,g_mass_mean hg hb Y x⟩

def gSample (ω : ProbabilityMeasure GramPoint) (Γ β : ℝ) (d : ℕ) :=
  (gBase ω Γ β d).prod (gaussianReal 0 1)

theorem g_integrable (hg : 0 ≤ Γ) (hb : 0 < β) (m : Measurable Y)
    (w : usableWeight ω.toMeasure (gOneW Γ hb Y)) (a : ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b)
    (d : ℕ) : Integrable (gWeight (d:=d) hb Y) (gSample ω Γ β d) := by
  have := free_prob hg hb 1
  have := g_base_prob hg hb ω d
  refine g_pos_fubini (g_weight_meas hb d m) (fun _ => Real.exp_pos _) (g_mass_int hg hb m w d) ?_
  have o : ∀ᵐ x ∂gBase ω Γ β d, ∀ i, admissiblePoint hb (x.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae (g_pi_all a d)
  filter_upwards [o] with x t
  exact ⟨Finset.prod_pos fun _ _ => Real.exp_pos _,g_mass_identity hb Y x t⟩

theorem g_normalizer (hg : 0 ≤ Γ) (hb : 0 < β) (m : Measurable Y)
    (w : usableWeight ω.toMeasure (gOneW Γ hb Y)) (a : ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b)
    (d : ℕ) :
    (∫ x, gWeight hb Y x ∂gSample ω Γ β d) = (∫ b, gOneW Γ hb Y b ∂ω.toMeasure)^d := by
  have := free_prob hg hb 1
  have := g_base_prob hg hb ω d
  have i := g_integrable hg hb m w a d
  rw [gSample,integral_prod _ i]
  have o : ∀ᵐ x ∂gBase ω Γ β d, ∀ i, admissiblePoint hb (x.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae (g_pi_all a d)
  refine Eq.trans (b:=∫ x, gMass hb Y x ∂gBase ω Γ β d)
    (integral_congr_ae (o.mono fun x h => g_mass_identity hb Y x h)) ?_
  rw [gBase,integral_prod _ (g_mass_int hg hb m w d)]
  simp_rw [g_mass_mean hg hb Y]
  change (∫ x, ∏ i, gOneW Γ hb Y (x i) ∂Measure.pi (fun _ : Fin d => ω.toMeasure)) = _
  rw [integral_fintype_prod_eq_pow (gOneW Γ hb Y),Fintype.card_fin]

omit [IsProbabilityMeasure μ] in
theorem g_mark_int {H J : P → ℝ} (i : Integrable H μ) (m : Measurable J)
    (b : ∀ x, |J x| ≤ 1) : Integrable (fun x => H x*J x) μ := by
  refine i.norm.mono' (i.aestronglyMeasurable.mul m.aestronglyMeasurable) ?_
  exact .of_forall fun x => by
    rw [norm_mul,Real.norm_eq_abs (J x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (b x)

theorem g_numerator (hg : 0 ≤ Γ) (hb : 0 < β) (t : Measurable Y)
    (w : usableWeight ω.toMeasure (gOneW Γ hb Y)) (a : ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    (∫ z, gWeight hb Y z * gMark hb l F z.1 ∂gSample ω Γ β d) =
      ∫ x, jointWeight d (gOneW Γ hb Y) x * finiteGain Γ hb Y l F x ∂iidPaths ω.toMeasure d := by
  have := free_prob hg hb 1
  have := g_base_prob hg hb ω d
  have : IsProbabilityMeasure (gSample ω Γ β d) := by unfold gSample;infer_instance
  have i := g_mark_int (g_integrable hg hb t w a d) ((g_mark_meas hb l F).comp measurable_fst)
    (fun z => g_mark_cap hb l b z.1)
  have j := g_mark_int (g_mass_int hg hb t w d) (g_mark_meas hb l F) (g_mark_cap hb l b)
  simp only [Function.comp_def] at i
  rw [gSample,integral_prod _ i]
  have o : ∀ᵐ x ∂gBase ω Γ β d, ∀ i, admissiblePoint hb (x.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae (g_pi_all a d)
  refine Eq.trans (b:=∫ x, gMass hb Y x * gMark hb l F x ∂gBase ω Γ β d) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [o] with x h
    rw [integral_mul_const,g_mass_identity hb Y x h]
  rw [gBase,integral_prod _ j]
  exact integral_congr_ae (.of_forall (g_mass_mark hg hb Y l F))

def gTrial (hb : 0 < β) (Y : GramPoint → ℝ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (z : Fin L → GDraw d) :=
  drawRatio (fun z => gWeight hb Y z * gMark hb l F z.1) (gWeight hb Y) z

theorem g_trial_limit (hg : 0 ≤ Γ) (hb : 0 < β) {Y : P → GramPoint → ℝ}
    (h : Measurable (Function.uncurry Y)) (g : P)
    (w : usableWeight ω.toMeasure (rowW Γ hb Y g)) (a : ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    Tendsto (fun L => ∫ z, gTrial hb (Y g) l F z ∂iidPaths (gSample ω Γ β d) L)
      atTop (𝓝 (conditionalGain Γ hb ω.toMeasure Y g l F)) := by
  have := g_base_prob hg hb ω d
  have : IsProbabilityMeasure (gSample ω Γ β d) := by unfold gSample;infer_instance
  have t : Measurable (Y g) := h.comp (measurable_const.prodMk measurable_id)
  have j := g_integrable hg hb t w a d
  have i := g_mark_int j ((g_mark_meas hb l F).comp measurable_fst)
    (fun z => g_mark_cap hb l b z.1)
  have z := g_normalizer hg hb t w a d
  have n := g_numerator hg hb t w a l b
  have r := g_weight_meas hb d t
  have v : 0 < ∫ x, gWeight hb (Y g) x ∂gSample ω Γ β d := by
    rw [z]
    exact pow_pos (zero_lt_one.trans_le (weight_mass w)) _
  have k := g_draw_limit (f:=fun x => gWeight hb (Y g) x * gMark hb l F x.1) (r.mul ((g_mark_meas hb l F).comp measurable_fst)) r i j
    (fun x => by
      rw [abs_mul,abs_of_pos (show 0 < gWeight hb (Y g) x from Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (g_mark_cap hb l b x.1))
    (fun _ => Real.exp_pos _) v
  rw [z,n] at k
  exact k
end SKGIntegrate

section SKGArrange


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
variable {Y : P → GramPoint → ℝ}

theorem g_move {R : Type} [MeasurableSpace R] (μ : Measure P) (ν : Measure T) (κ : Measure R)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {F : P × T × R → ℝ} (m : Tame F) :
    (∫ x, ∫ z, F (x,z) ∂ν.prod κ ∂μ) = ∫ g, ∫ z, F (z.1,g,z.2) ∂μ.prod κ ∂ν := by
  let H := fun z : (P × T) × R => F (z.1.1,z.1.2,z.2)
  have h : Tame H := pair_tame (f:=F) (r:=fun z : (P × T) × R => (z.1.1,z.1.2,z.2)) m (by fun_prop)
  have a (x) : (∫ z, F (x,z) ∂ν.prod κ) = ∫ y, ∫ r, F (x,y,r) ∂κ ∂ν :=
    integral_prod _ (tame_int (tame_row m x))
  have b (y) : (∫ z, F (z.1,y,z.2) ∂μ.prod κ) = ∫ x, ∫ r, F (x,y,r) ∂κ ∂μ :=
    integral_prod _ (tame_int (pair_tame (r:=fun z : P × R => (z.1,y,z.2)) m (by fun_prop)))
  simp_rw [a,b]
  have i := tame_int (μ:=μ.prod ν) (tame_avg h κ)
  exact (integral_prod _ i).symm.trans (integral_prod_symm _ i)

theorem g_combine (μ : Measure P) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : ℕ) :
    MeasurePreserving (fun x : (Fin L → P) × (Fin L → T) => fun i => (x.1 i,x.2 i))
      ((iidPaths μ L).prod (iidPaths ν L)) (iidPaths (μ.prod ν) L) :=
  MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow P T (Fin L))
    (measurePreserving_arrowProdEquivProdArrow P T (Fin L) (fun _ => μ) (fun _ => ν))

theorem g_trial_meas (hb : 0 < β) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (h : Measurable (Function.uncurry Y)) (L : ℕ) :
    Measurable (fun z : P × (Fin L → GDraw d) => gTrial hb (Y z.1) l F z.2) := by
  have r (i : Fin L) : Measurable (fun z : P × (Fin L → GDraw d) =>
      gWeight hb (Y z.1) (z.2 i)) := by
    have t : Measurable (fun z : P × (Fin L → GDraw d) => z.2 i) :=
      (measurable_pi_apply _).comp measurable_snd
    exact (((g_total_meas d β h).comp (measurable_fst.prodMk t.fst)).add
      (((g_var_meas hb d).sqrt.comp t.fst).mul t.snd)).exp
  unfold gTrial drawRatio drawMeanOf
  exact ((Finset.measurable_fun_sum _ fun i _ => (r i).mul
    ((g_mark_meas hb l F).comp ((measurable_pi_apply i).comp measurable_snd).fst)).div
    measurable_const).div ((Finset.measurable_fun_sum _ fun i _ => r i).div measurable_const)

theorem g_trial_cap (hb : 0 < β) (Y : GramPoint → ℝ) (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ}
    (b : ∀ B, |F B| ≤ 1) (z : Fin L → GDraw d) : |gTrial hb Y l F z| ≤ 1 := by
  unfold gTrial
  apply g_draw_bound _ (fun _ => Real.exp_pos _)
  intro x
  rw [abs_mul,abs_of_pos (show 0 < gWeight hb Y x from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (g_mark_cap hb l b x.1)

def gMixTrial (hb : 0 < β) (Y : P → GramPoint → ℝ) (l : Fin m → Fin d)
    (F : PinPanel d →ᵇ ℝ) (z : GTable L d × P × (Fin L → ℝ)) :=
  gTrial hb (Y z.2.1) l F (fun i => (z.1 i,z.2.2 i))

theorem g_mixed_tame (hb : 0 < β) (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ}
    (b : ∀ B, |F B| ≤ 1) (h : Measurable (Function.uncurry Y)) (L : ℕ) :
    Tame (gMixTrial (L:=L) hb Y l F) := by
  let r := fun z : GTable L d × P × (Fin L → ℝ) => (z.2.1,fun i => (z.1 i,z.2.2 i))
  have m := (g_trial_meas hb l F h L).comp (show Measurable r by unfold r;fun_prop)
  exact ⟨m,1,fun z => g_trial_cap hb (Y z.2.1) l b (r z).2⟩

omit [MeasurableSpace P] in
theorem g_read_trial (hb : 0 < β) (Y : P → GramPoint → ℝ) (l : Fin m → Fin d)
    (F : PinPanel d →ᵇ ℝ) (x : GTable L d) (z : P × (Fin L → ℝ)) :
    gRead (fun i => gMark hb l F (x i))
      (fun i => gTotal β (Y z.1) (x i)+gDev hb (x i)*z.2 i) = gMixTrial hb Y l F (x,z) := rfl
end SKGArrange

section SKGFixed


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
def gObserve (Γ β : ℝ) (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (A : PinPanel (L*d)) :=
  feedAverage (L:=L) Γ β l F (0,A)

theorem g_observe_cont [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Continuous (gObserve Γ β L l F) :=
  (feed_integral_cont hg hb l F).comp (continuous_const.prodMk continuous_id)

theorem g_unit {H : P → ℝ} (m : Measurable H) (b : ∀ x, |H x| ≤ 1) : |∫ p, H p ∂μ| ≤ 1 := by
  have t : Tame H := ⟨m,1,b⟩
  exact (abs_integral_le_integral_abs ..).trans
    ((integral_mono (tame_int t).abs (integrable_const 1) b).trans_eq (by simp))

theorem g_observe_cap [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (A : PinPanel (L*d)) :
    |gObserve Γ β L l F A| ≤ 1 := by
  have := free_prob hg hb 1
  exact g_unit (tame_row (feed_tame (L:=L) β l F) (0,A)).1 (fun _ => gram_reading_cap _)

def gObserved (Γ : ℝ) (hb : 0 < β) (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (ω : ProbabilityMeasure GramPoint) :=
  ∫ x, gObserve Γ β L l F (gramPanel hb x) ∂iidPaths ω.toMeasure (L*d)

theorem g_observed_meas [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) : Measurable (gObserved Γ hb L l F) :=
  (((g_observe_cont (L:=L) hg hb l F).comp (j_gram_cont hb)).measurable.stronglyMeasurable.integral_kernel
    (κ:=jSamples directingKernel (L*d))).measurable

theorem g_observed_cap [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (ω : ProbabilityMeasure GramPoint) :
    |gObserved Γ hb L l F ω| ≤ 1 :=
  g_unit ((g_observe_cont hg hb l F).comp (j_gram_cont hb)).measurable
    (fun _ => g_observe_cap hg hb l F _)

theorem g_flat (μ : Measure P) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L d : ℕ) :
    MeasurePreserving (fun x : Fin L → (Fin d → P) × (Fin d → T) =>
      (flattenRows (fun i => (x i).1), flattenRows (fun i => (x i).2)))
      (iidPaths ((iidPaths μ d).prod (iidPaths ν d)) L)
      ((iidPaths μ (L*d)).prod (iidPaths ν (L*d))) := by
  have h := measurePreserving_arrowProdEquivProdArrow (Fin d → P) (Fin d → T)
    (Fin L) (fun _ => iidPaths μ d) (fun _ => iidPaths ν d)
  have a : MeasurePreserving flattenRows (iidPaths (iidPaths μ d) L) (iidPaths μ (L*d)) :=
    ⟨flat_meas L d,flat_iid μ L d⟩
  have b : MeasurePreserving flattenRows (iidPaths (iidPaths ν d) L) (iidPaths ν (L*d)) :=
    ⟨flat_meas L d,flat_iid ν L d⟩
  exact (a.prod b).comp h

theorem g_feed_mean [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (ω : ProbabilityMeasure GramPoint) :
    gObserved Γ hb L l F ω = ∫ x, gFeed hb l F x ∂iidPaths (gBase ω Γ β d) L := by
  have := free_prob hg hb 1
  let r := fun z : (Fin (L*d) → GramPoint) × (Fin (L*d) → History 1) =>
    (((0:ℝ),gramPanel hb z.1),z.2)
  have k := pair_tame (r:=r) (feed_tame (L:=L) β l F)
    ((measurable_const.prodMk ((j_gram_cont hb).measurable.comp measurable_fst)).prodMk measurable_snd)
  have i := tame_int (μ:=(iidPaths ω.toMeasure (L*d)).prod (iidPaths (freeLoops 1 Γ β) (L*d))) k
  exact (integral_prod _ i).symm.trans (sampled_integral (g_flat ω.toMeasure (freeLoops 1 Γ β) L d) k.1).symm
end SKGFixed

section SKGBridge


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
variable {Y : P → GramPoint → ℝ}

def gTrialAvg (Γ : ℝ) (hb : 0 < β) (ω : ProbabilityMeasure GramPoint) (Y : P → GramPoint → ℝ)
    (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (g : P) :=
  ∫ z, gTrial hb (Y g) l F z ∂iidPaths (gSample ω Γ β d) L

theorem g_sample_prob (hg : 0 ≤ Γ) (hb : 0 < β) (ω : ProbabilityMeasure GramPoint) (d : ℕ) :
    IsProbabilityMeasure (gSample ω Γ β d) := by
  have := g_base_prob hg hb ω d
  unfold gSample
  infer_instance

theorem g_trial_avg_meas (hg : 0 ≤ Γ) (hb : 0 < β) (ω : ProbabilityMeasure GramPoint)
    (h : Measurable (Function.uncurry Y)) (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Measurable (gTrialAvg Γ hb ω Y L l F) := by
  have := g_sample_prob hg hb ω d
  exact (g_trial_meas hb l F h L).stronglyMeasurable.integral_prod_right'.measurable

theorem g_trial_section (hb : 0 < β) (h : Measurable (Function.uncurry Y))
    (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (g : P) :
    Measurable (gTrial (L:=L) hb (Y g) l F) := by
  have s := (g_trial_meas hb l F h L).comp
    ((show Measurable (fun _ : Fin L → GDraw d => g) from measurable_const).prodMk measurable_id)
  exact s

theorem g_trial_avg_cap (hg : 0 ≤ Γ) (hb : 0 < β) (ω : ProbabilityMeasure GramPoint)
    (h : Measurable (Function.uncurry Y)) (L : ℕ) (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ}
    (b : ∀ B, |F B| ≤ 1) (g : P) : |gTrialAvg Γ hb ω Y L l F g| ≤ 1 := by
  have := g_sample_prob hg hb ω d
  exact g_unit (g_trial_section hb h L l F g) (g_trial_cap hb _ l b)

theorem g_trial_average (hg : 0 ≤ Γ) (hb : 0 < β) (ω : ProbabilityMeasure GramPoint)
    (h : Measurable (Function.uncurry Y)) (L : ℕ) (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ}
    (b : ∀ B, |F B| ≤ 1) (μ : Measure P) [IsProbabilityMeasure μ] :
    (∫ x, ∫ z, gMixTrial hb Y l F (x,z) ∂μ.prod (white (Fin L)) ∂iidPaths (gBase ω Γ β d) L) =
      ∫ g, gTrialAvg Γ hb ω Y L l F g ∂μ := by
  have := g_base_prob hg hb ω d
  rw [g_move _ _ _ (g_mixed_tame hb l b h L)]
  apply integral_congr_ae
  filter_upwards with g
  exact sampled_integral (g_combine (gBase ω Γ β d) (gaussianReal 0 1) L)
    (g_trial_section hb h L l F g)

theorem g_table_ae (hg : 0 ≤ Γ) (hb : 0 < β) (d L : ℕ) {R : GramPoint → Prop}
    (w : ∀ᵐ b ∂ω.toMeasure, R b) :
    ∀ᵐ x ∂iidPaths (gBase ω Γ β d) L, ∀ i j, R ((x i).1 j) := by
  have := free_prob hg hb 1
  have := g_base_prob hg hb ω d
  exact g_pi_all (μ:=gBase ω Γ β d) (R:=fun x => ∀ j, R (x.1 j))
    (Measure.quasiMeasurePreserving_fst.ae (g_pi_all w d)) L

theorem g_finite_bridge [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (e : GFrame v) (u : StrictMono N)
    (a : ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b) (w : ∀ᵐ b ∂ω.toMeasure, gConverges v β N b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    gObserved Γ hb L l F ω = ∫ g, gTrialAvg Γ hb ω (gField v β N) L l F g ∂gNoise := by
  rw [g_feed_mean hg hb,← g_trial_average hg hb ω (g_field_meas ..) L l b gNoise]
  apply integral_congr_ae
  filter_upwards [g_table_ae hg hb d L a,g_table_ae hg hb d L w] with x r s
  exact g_feed_eval hb e u l b x r s

theorem g_averaged_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : fieldMarginals hb ω.toMeasure μ Y)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    Tendsto (fun L => ∫ g, gTrialAvg Γ hb ω Y L l F g ∂μ) atTop
      (𝓝 (∫ g, conditionalGain Γ hb ω.toMeasure Y g l F ∂μ)) := by
  apply g_dom (H:=fun L => gTrialAvg Γ hb ω Y L l F) (fun L => g_trial_avg_meas hg hb ω h.1 L l F)
    (fun L => g_trial_avg_cap hg hb ω h.1 L l b)
  filter_upwards [(field_mass_control hg h).2] with g q
  exact g_trial_limit hg hb h.1 g q (h.2.1.mono fun _ v => v.1) l b

theorem g_identified (hg : 0 ≤ Γ) (hb : 0 < β) (e : GFrame v) (u : StrictMono N)
    (h : fieldMarginals hb ω.toMeasure gNoise (gField v β N))
    (s : ∀ᵐ b ∂ω.toMeasure, gConverges v β N b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    Tendsto (fun L => gObserved Γ hb L l F ω) atTop
      (𝓝 (∫ g, conditionalGain Γ hb ω.toMeasure (gField v β N) g l F ∂gNoise)) := by
  refine (g_averaged_limit hg hb h l b).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L r
  have : NeZero L := ⟨r.ne'⟩
  exact (g_finite_bridge hg hb e u (h.2.1.mono fun _ v => v.1) s l b).symm
end SKGBridge

section SKGEvaluation


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}
theorem g_batch_disintegrate [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β)
    (w : ∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    batchValue Γ β Λ l F L = ∫ ω, gObserved Γ hb L l F ω ∂ξ.toMeasure := by
  let V : PinPanel (L*d) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (gObserve Γ β L l F) (g_observe_cont hg hb l F) 1 fun A => by
      rw [Real.norm_eq_abs]
      exact g_observe_cap hg hb l F A
  exact w (L*d) V

theorem g_batch_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (w : ∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure)
    (e : GFrame v) (u : StrictMono N)
    (r : ∀ᵐ ω ∂ξ.toMeasure, fieldMarginals hb ω.toMeasure gNoise (gField v β N) ∧
        ∀ᵐ b ∂ω.toMeasure, gConverges v β N b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    Tendsto (batchValue Γ β Λ l F) atTop
      (𝓝 (∫ ω, ∫ g, conditionalGain Γ hb ω.toMeasure (gField v β N) g l F ∂gNoise ∂ξ.toMeasure)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [fun n => g_batch_disintegrate (L:=n+1) hg hb w l F]
  apply g_dom (H:=fun n => gObserved Γ hb (n+1) l F)
    (fun _ => g_observed_meas hg hb l F) (fun _ => g_observed_cap hg hb l F)
  filter_upwards [r] with ω t
  exact (tendsto_add_atTop_iff_nat 1).mpr (g_identified hg hb e u t.1 t.2 l b)

theorem deleted_evaluation :
    ∀ {Γ β : ℝ} (_hg : 0 ≤ Γ) (hb : 0 < β) (Λ : JointPanels)
    (ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)),
    (∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure) →
    (∀ᵐ ω ∂ξ.toMeasure, ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b) →
    ∃ (μ : ProbabilityMeasure (ℕ → ℝ)) (Y : (ℕ → ℝ) → GramPoint → ℝ),
      Measurable (Function.uncurry Y) ∧
      (∀ᵐ ω ∂ξ.toMeasure, fieldMarginals hb ω.toMeasure μ.toMeasure Y) ∧
      ∀ d m (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
        Tendsto (batchValue Γ β Λ l F) atTop
          (𝓝 (∫ ω, ∫ g, conditionalGain Γ hb ω.toMeasure Y g l F ∂μ.toMeasure ∂ξ.toMeasure)) := by
  intro Γ β hg hb Λ ξ w a
  obtain ⟨v,N,e,u,k,r⟩ := common_gaussian hb a
  refine ⟨⟨gNoise,inferInstance⟩,gField v β N,k,r.mono fun _ t => t.1,?_⟩
  intro d m l F b
  exact g_batch_limit hg hb w e u r l b

theorem restored_thermal_all_arities :
    ∀ {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {M : ℕ → ℕ}
    {ν : ProbabilityMeasure (GridSpace β)} {ρ : ProbabilityMeasure CloneRetained}
    {η : ProbabilityMeasure (R102RetainedGrid β)}, atLastSite hg hb M ν ρ η →
    ∃ R : ℕ → (d : ℕ) → ℕ → FullBlocks → (Fin d ↪ ℕ),
      (∀ j d n i, MeasurableSet {A | R j d n A = i}) ∧
      ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ τ : ProbabilityMeasure ℝ, ∀ d, 2 ≤ d →
        let r := fun n => R j d n x.1
        Tendsto (fun n => panelRead (r n) x.1) atTop (𝓝 (physicalSplit hb x j d)) ∧
        ∀ m (l : Fin m → Fin d), Tendsto
          (fun n => restoredMean ρ x (cloneGlobalMomentKey (r n) l)) atTop
          (𝓝 (∫ y, ∏ i : Fin d, (∫ p, (timeMean β 0 p) ^
            (Finset.univ.filter (fun a : Fin m => l a = i)).card
            ∂thermalTilt Γ hb (x.1 (j,j)) (cloneActualDualRadius hb x j) y)
            ∂τ.toMeasure)) :=
  directing_reduction deleted_directing deleted_evaluation
end SKGEvaluation

-- REPORTS
end SK
end
end
#check SK.g_inner
#print axioms SK.g_inner
#check SK.g_var_meas
#print axioms SK.g_var_meas
#check SK.g_total_meas
#print axioms SK.g_total_meas
#check SK.g_weight_meas
#print axioms SK.g_weight_meas
#check SK.g_mark_meas
#print axioms SK.g_mark_meas
#check SK.g_mass_meas
#print axioms SK.g_mass_meas
#check SK.g_mass_identity
#print axioms SK.g_mass_identity
#check SK.g_mass_mean
#print axioms SK.g_mass_mean
#check SK.g_mass_mark
#print axioms SK.g_mass_mark
#check SK.g_pi_all
#print axioms SK.g_pi_all
#check SK.g_pos_fubini
#print axioms SK.g_pos_fubini
#check SK.g_base_prob
#print axioms SK.g_base_prob
#check SK.g_mass_int
#print axioms SK.g_mass_int
#check SK.g_integrable
#print axioms SK.g_integrable
#check SK.g_normalizer
#print axioms SK.g_normalizer
#check SK.g_mark_int
#print axioms SK.g_mark_int
#check SK.g_numerator
#print axioms SK.g_numerator
#check SK.g_trial_limit
#print axioms SK.g_trial_limit
#check SK.g_move
#print axioms SK.g_move
#check SK.g_combine
#print axioms SK.g_combine
#check SK.g_trial_meas
#print axioms SK.g_trial_meas
#check SK.g_trial_cap
#print axioms SK.g_trial_cap
#check SK.g_mixed_tame
#print axioms SK.g_mixed_tame
#check SK.g_read_trial
#print axioms SK.g_read_trial
#check SK.g_observe_cont
#print axioms SK.g_observe_cont
#check SK.g_unit
#print axioms SK.g_unit
#check SK.g_observe_cap
#print axioms SK.g_observe_cap
#check SK.g_observed_meas
#print axioms SK.g_observed_meas
#check SK.g_observed_cap
#print axioms SK.g_observed_cap
#check SK.g_flat
#print axioms SK.g_flat
#check SK.g_feed_mean
#print axioms SK.g_feed_mean
#check SK.g_sample_prob
#print axioms SK.g_sample_prob
#check SK.g_trial_avg_meas
#print axioms SK.g_trial_avg_meas
#check SK.g_trial_section
#print axioms SK.g_trial_section
#check SK.g_trial_avg_cap
#print axioms SK.g_trial_avg_cap
#check SK.g_trial_average
#print axioms SK.g_trial_average
#check SK.g_table_ae
#print axioms SK.g_table_ae
#check SK.g_finite_bridge
#print axioms SK.g_finite_bridge
#check SK.g_averaged_limit
#print axioms SK.g_averaged_limit
#check SK.g_identified
#print axioms SK.g_identified
#check SK.g_batch_disintegrate
#print axioms SK.g_batch_disintegrate
#check SK.g_batch_limit
#print axioms SK.g_batch_limit
#check SK.deleted_evaluation
#print axioms SK.deleted_evaluation
#check SK.restored_thermal_all_arities
#print axioms SK.restored_thermal_all_arities
