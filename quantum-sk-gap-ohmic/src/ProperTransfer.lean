module
public import PassiveGap
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.NoncommRing
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic


/-! Weights -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

def dm (f : ℝ → ℝ) := volume.withDensity fun t => ENNReal.ofReal (f t)
def mass (P : Measure ℝ) := ∫ _t, (1:ℝ) ∂P
def weighted (P : Measure ℝ) (v L : ℝ) := ∫ t, cap v L t ∂P

theorem dm_finite {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) :
    IsFiniteMeasure (dm f) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)]
  exact ENNReal.ofReal_ne_top

theorem dm_int {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ t, 0 ≤ f t) (g : ℝ → ℝ) :
    (∫ t, g t ∂dm f) = ∫ t, g t * f t := by
  rw [dm, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,mul_comm]

theorem dm_integrable {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ t, 0 ≤ f t) (g : ℝ → ℝ) :
    Integrable g (dm f) ↔ Integrable (fun t => g t * f t) := by
  rw [dm]
  have a := integrable_withDensity_iff_integrable_coe_smul₀
    (g := g) (μ := (volume : Measure ℝ)) hf.real_toNNReal.aemeasurable
  simpa only [Real.coe_toNNReal _ (hn _),ENNReal.coe_nnreal_eq,ENNReal.ofReal_coe_nnreal,
    smul_eq_mul,mul_comm] using a

theorem cap_sub {v L : ℝ} (hv : 0 ≤ v) (hL : 0 ≤ L) (t s : ℝ) :
    cap v L (t+s) ≤ cap v L t * cap v L s := by
  unfold cap
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hv
  have a := abs_nonneg t
  have b := abs_nonneg s
  have e := abs_add_le t s
  simp only [min_def]
  split_ifs <;> linarith

theorem cap_pos (v L t : ℝ) : 0 < cap v L t := Real.exp_pos _

theorem cap_ge {v L : ℝ} (hv : 0 ≤ v) (hL : 0 ≤ L) (t : ℝ) : 1 ≤ cap v L t :=
  Real.one_le_exp (mul_nonneg hv (le_min (abs_nonneg _) hL))

theorem cap_upper {v : ℝ} (hv : 0 ≤ v) (L t : ℝ) : cap v L t ≤ Real.exp (v*L) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)

theorem inc_upper {v : ℝ} (hv : 0 ≤ v) (L t : ℝ) :
    cap v L t - 1 ≤ v*|t| * cap v L t := by
  let x := v * min |t| L
  have q := Real.one_sub_le_exp_neg x
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at q
  have a : x ≤ v * |t| := mul_le_mul_of_nonneg_left (min_le_left _ _) hv
  change Real.exp x - 1 ≤ v*|t| *Real.exp x
  linarith [mul_le_mul_of_nonneg_right a (Real.exp_pos x).le]

theorem weight_int (P : Measure ℝ) [IsFiniteMeasure P] {v : ℝ} (hv : 0 ≤ v) (L : ℝ) :
    Integrable (cap v L) P := by
  apply (integrable_const (Real.exp (v*L))).mono'
    ((show Continuous (cap v L) by unfold cap; fun_prop).aestronglyMeasurable)
  exact ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (cap_pos v L t).le]; exact cap_upper hv L t

theorem weight_nn (P : Measure ℝ) (v L : ℝ) : 0 ≤ weighted P v L :=
  integral_nonneg (fun t => (cap_pos v L t).le)

theorem weight_conv (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {v L : ℝ} (hv : 0 ≤ v) (hL : 0 ≤ L) :
    weighted (P ∗ Q) v L ≤ weighted P v L * weighted Q v L := by
  have h : IsFiniteMeasure (P ∗ Q) := by unfold Measure.conv; infer_instance
  unfold weighted
  rw [Measure.conv,integral_map (by fun_prop) (weight_int _ hv L).aestronglyMeasurable,
    ← integral_prod_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => (cap_pos _ _ _).le)
    ((weight_int _ hv L).mul_prod (weight_int _ hv L))
    (ae_of_all _ fun _ => cap_sub hv hL _ _)

theorem renewal_cap {G K P : Measure ℝ} [IsFiniteMeasure G] [IsFiniteMeasure K]
    [IsFiniteMeasure P] (r : G = P + P ∗ (K ∗ G)) {v L : ℝ} (hv : 0 ≤ v) (hL : 0 ≤ L) :
    weighted G v L ≤ weighted P v L + weighted P v L * (weighted K v L * weighted G v L) := by
  have : IsFiniteMeasure (K ∗ G) := by unfold Measure.conv; infer_instance
  have : IsFiniteMeasure (P ∗ (K ∗ G)) := by unfold Measure.conv; infer_instance
  calc
    _ = weighted P v L + weighted (P ∗ (K ∗ G)) v L := by
      exact (congrArg (fun M => weighted M v L) r).trans
        (integral_add_measure (weight_int _ hv L) (weight_int _ hv L))
    _ ≤ _ := add_le_add le_rfl ((weight_conv _ _ hv hL).trans
      (mul_le_mul_of_nonneg_left (weight_conv _ _ hv hL) (weight_nn _ _ _)))

end Transfer
end
end

/-! Bath -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ} {N K : ℝ → ℝ}

theorem line_bound (a : Inelastic μ) (t : ℝ) : line μ t ≤ μ.real univ := by
  have h : (∫ _ : ℝ, (1:ℝ) ∂μ) = μ.real univ := by simp
  rw [← h,line]
  apply integral_mono_ae (line_int a t) (integrable_const _)
  filter_upwards [a.positive] with w hw
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))

theorem first_bound (a : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ) (t : ℝ) :
    |t| * line μ t ≤ ∫ w, 2/w ∂μ := by
  rw [line, ← integral_const_mul]
  apply integral_mono_ae ((line_int a t).const_mul _) hi
  filter_upwards [a.positive] with w hw
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hw]
  nlinarith [Real.add_one_le_exp (w * |t|),Real.exp_pos (w * |t|)]

structure Bath (μ : Measure ℝ) (α : ℝ) (N K : ℝ → ℝ) : Prop where
  ha : 0 ≤ α
  nn : ∀ t, 0 ≤ N t
  nm : Measurable N
  ni : Integrable N
  quad : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, N t ≤ C * line μ t ^ 2
  split : ∀ t, K t = α * line μ t + N t

theorem poly_bath {ι : Type*} (a : Inelastic μ) (hi : Integrable (line μ))
    (ha : 0 ≤ α) (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) : Bath μ α N K := by
  let C := ∑ i ∈ I, c i * μ.real univ ^ (j i-2)
  have hc0 : 0 ≤ C := Finset.sum_nonneg fun i h =>
    mul_nonneg (hc i h) (pow_nonneg measureReal_nonneg _)
  have nn (t : ℝ) : 0 ≤ N t := by
    rw [hn]
    exact Finset.sum_nonneg fun i h => mul_nonneg (hc i h) (pow_nonneg (line_nn μ t) _)
  have b (t : ℝ) : N t ≤ C * line μ t ^ 2 := by
    rw [hn]
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i h => ?_
    rw [mul_assoc]
    have eq : line μ t ^ j i = line μ t ^ (j i - 2) * line μ t ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (hj i h)]
    rw [eq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (line_nn _ _) (line_bound a _) _) (sq_nonneg _)) (hc i h)
  have m : Measurable N := by
    rw [funext hn]
    have := continuous_line a
    fun_prop
  refine ⟨ha,nn,m,?_,⟨C,hc0,b⟩,hk⟩
  apply (hi.const_mul (C*μ.real univ)).mono' m.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (nn _)]
  apply (b t).trans
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (line_bound a t) hc0) (line_nn _ _)

variable (b : Bath μ α N K)
include b
omit [IsFiniteMeasure μ] in
theorem bath_nn (t : ℝ) : 0 ≤ K t := by
  rw [b.split]
  exact add_nonneg (mul_nonneg b.ha (line_nn _ _)) (b.nn t)

theorem bath_meas (h : Inelastic μ) : Measurable K := by
  rw [funext b.split]
  exact (measurable_const.mul (continuous_line h).measurable).add b.nm

omit [IsFiniteMeasure μ] in
theorem bath_int (hi : Integrable (line μ)) : Integrable K := by
  rw [funext b.split]
  exact (hi.const_mul α).add b.ni

theorem bath_slope (h : Inelastic μ) (hi : Integrable (fun w => 2/w) μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| * N t ≤ B * line μ t := by
  obtain ⟨C,hC,hb⟩ := b.quad
  let X := ∫ w, 2/w ∂μ
  have hp : 0 ≤ X := by
    apply integral_nonneg_of_ae
    filter_upwards [h.positive] with w hw
    positivity
  refine ⟨C*X,mul_nonneg hC hp,fun t => ?_⟩
  calc
    _ ≤ |t| * (C * line μ t ^ 2) := mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    _ = C * (|t| * line μ t) * line μ t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (first_bound h hi t) hC) (line_nn _ _)

end Transfer
end
end

/-! Renewal -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ}

/-- Stationary unweighted data, with the renewal identity in measures. -/
structure Stationary (μ : Measure ℝ) (ν : Measure H) (u : H → ℝ)
    (K : ℝ → ℝ) (G : H → ℝ → ℝ) (P : H → Measure ℝ) : Prop where
  nn : ∀ i t, 0 ≤ G i t
  joint : Measurable (Function.uncurry G)
  gi : ∀ i, Integrable (G i)
  mean : ∀ t, (∫ i, G i t ∂ν) = line μ t
  atZero : ∀ i, (∫ t, G i t) = u i
  finite : ∀ i, IsFiniteMeasure (P i)
  renew : ∀ i, dm (G i) = P i + P i ∗ (dm K ∗ dm (G i))

omit [IsFiniteMeasure μ] in
theorem ave_int (a : Stationary μ ν u K G P) (hu : Integrable u ν)
    {v : ℝ} (hv : 0 ≤ v) (L : ℝ) :
    (∫ i, weighted (dm (G i)) v L ∂ν) = capped μ v L := by
  have hc : Continuous (cap v L) := by unfold cap; fun_prop
  have hi : Integrable (Function.uncurry G) (ν.prod volume) := by
    apply (integrable_prod_iff a.joint.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ a.gi,hu.congr ?_⟩
    filter_upwards with i
    change u i = ∫ t, ‖G i t‖
    simp only [Real.norm_of_nonneg (a.nn _ _),a.atZero]
  have hi' : Integrable (Function.uncurry (fun i t => cap v L t * G i t)) (ν.prod volume) :=
    hi.bdd_mul (hc.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => by
        change ‖cap v L p.2‖ ≤ Real.exp (v*L)
        rw [Real.norm_of_nonneg (cap_pos _ _ _).le]; exact cap_upper hv _ _)
  have gm (i : H) : Measurable (G i) :=
    a.joint.comp (measurable_const.prodMk measurable_id)
  unfold weighted capped
  simp_rw [fun i => dm_int (gm i) (a.nn i)]
  rw [integral_integral_swap hi']
  simp_rw [integral_const_mul,a.mean]

theorem mass_conv (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    mass (P ∗ Q) = mass P * mass Q := by
  rw [mass,Measure.conv,integral_map (by fun_prop) (by fun_prop)]
  simpa [mass] using integral_prod_mul (μ := P) (ν := Q)
    (fun _ => (1:ℝ)) (fun _ => (1:ℝ))

omit [IsProbabilityMeasure ν] [IsFiniteMeasure μ] in
theorem pmass (a : Stationary μ ν u K G P) (ki : Integrable K) (km : Measurable K)
    (kn : ∀ t, 0 ≤ K t) (hk : k = ∫ t, K t) (i : H) :
    mass (P i) = u i / (1+k*u i) := by
  have gm : Measurable (G i) := a.joint.comp (measurable_const.prodMk measurable_id)
  have g : mass (dm (G i)) = u i := by
    rw [mass,dm_int gm (a.nn i)]; simpa using a.atZero i
  have h : mass (dm K) = k := by rw [mass,dm_int km kn,hk]; simp
  have := a.finite i
  have := dm_finite ki kn
  have := dm_finite (a.gi i) (a.nn i)
  have : IsFiniteMeasure (dm K ∗ dm (G i)) := by unfold Measure.conv; infer_instance
  have : IsFiniteMeasure (P i ∗ (dm K ∗ dm (G i))) := by unfold Measure.conv; infer_instance
  have e := congrArg mass (a.renew i)
  have e' : mass (P i + P i ∗ (dm K ∗ dm (G i))) =
      mass (P i) + mass (P i ∗ (dm K ∗ dm (G i))) :=
    integral_add_measure (integrable_const _) (integrable_const _)
  rw [e',mass_conv,mass_conv,g,h] at e
  have h0 : 0 ≤ k := hk.symm ▸ integral_nonneg kn
  have h1 : 0 ≤ u i := (a.atZero i) ▸ integral_nonneg (a.nn i)
  rw [eq_div_iff (by positivity)]
  linarith

theorem fast_cap (b : Bath μ α N K) (a : Inelastic μ) (hi : Integrable (line μ))
    (hc : Integrable (fun w => 2/w) μ) (hk : k = ∫ t, K t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v L : ℝ, 0 < v → 0 ≤ L →
      weighted (dm K) v L ≤ k + α*(capped μ v L - ∫ t, line μ t) + v*B*capped μ v L := by
  obtain ⟨B,hB,bd⟩ := bath_slope b a hc
  refine ⟨B,hB,fun v L hv _ => ?_⟩
  have c := cap_int hi hv L
  have n : Integrable (fun t => cap v L t*N t) :=
    b.ni.bdd_mul ((show Continuous (cap v L) by unfold cap; fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (cap_pos _ _ _).le]
        exact cap_upper hv.le L t)
  have e : ∫ t, cap v L t*N t ≤ (∫ t, N t) + v*B*capped μ v L := by
    unfold capped
    rw [← integral_const_mul, ← integral_add b.ni (c.const_mul _)]
    apply integral_mono n (b.ni.add (c.const_mul _))
    intro t
    change cap v L t * N t ≤ N t + v*B*(cap v L t*line μ t)
    linarith [mul_le_mul_of_nonneg_right (inc_upper hv.le L t) (b.nn t),
      mul_le_mul_of_nonneg_left (bd t) (mul_nonneg hv.le (cap_pos v L t).le)]
  rw [weighted,dm_int (bath_meas b a) (bath_nn b),hk]
  simp_rw [b.split, mul_add, show ∀ t, cap v L t*(α*line μ t) = α*(cap v L t*line μ t)
    from fun t => by ring]
  rw [integral_add (c.const_mul _) n,integral_add (hi.const_mul _) b.ni,
    integral_const_mul,integral_const_mul]
  unfold capped at *
  linarith

end Transfer
end
end

/-! Trial -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

def CappedTransfer {ι : Type} (K : ℝ → ℝ) (P : ι → Measure ℝ) (Γ : ℝ) :=
  ∀ b : ℝ, b < Γ → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ v : ℝ in 𝓝[>] 0, ∀ L : ℝ, 0 ≤ L → weighted (dm K) v L ≤ b →
      ∀ i, weighted (P i) v L - mass (P i) ∈ Icc 0 δ

theorem trial_from_line (a : Dyson μ ν u U α J) (b : Bath μ α N K)
    (g : Stationary μ ν u K G P) (hk : k = ∫ t, K t) (hΓ : k < Γ)
    (cp : CappedTransfer K P Γ) : Trial μ ν u k α := by
  let M := (k+Γ)/2
  have km : k < M := by unfold M; linarith
  have mg : M < Γ := by unfold M; linarith
  let X := ∫ t, line μ t
  obtain ⟨B,hB,hcap⟩ := fast_cap b a.inelastic a.time a.chi hk
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, k+α*e+e^2 < M := by
    have hc : Continuous (fun e : ℝ => k+α*e+e^2) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      (hc.continuousAt.eventually (gt_mem_nhds (show k+α*0+0^2 < M by simpa using km)))
  filter_upwards [ev,self_mem_nhdsWithin] with e hm he
  change 0 < e at he
  have hv : ∀ᶠ v : ℝ in 𝓝[>] 0, v*B*(X+e) < e^2 := by
    have hc : Continuous (fun v : ℝ => v*B*(X+e)) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      (hc.continuousAt.eventually (gt_mem_nhds (show 0*B*(X+e) < e^2 by simpa using sq_pos_of_pos he)))
  obtain ⟨v,hv,hp,hv0⟩ := (hv.and ((cp M mg (e^2) (by positivity)).and
    (eventually_mem_nhdsWithin))).exists
  change 0 < v at hv0
  refine ⟨v,hv0,fun L hL hR => ?_⟩
  let D := weighted (dm K) v L
  let Y := fun i => weighted (dm (G i)) v L
  have D0 : 0 ≤ D := weight_nn _ _ _
  have D1 : D ≤ k + α*e+e^2 := by
    have s := mul_le_mul_of_nonneg_left (show capped μ v L - X ≤ e by
      unfold X; linarith) a.nn
    have t := mul_le_mul_of_nonneg_left hR (mul_nonneg hv0.le hB)
    unfold X at *
    exact (hcap v L hv0 hL).trans (by linarith)
  have hd := hp L hL (D1.trans hm.le)
  refine ⟨D,fun i => Y i/(1+D*Y i),⟨D0,D1⟩,?_,?_⟩
  · filter_upwards with i
    have y : 0 ≤ Y i := weight_nn _ _ _
    have := g.finite i
    have := dm_finite (g.gi i) (g.nn i)
    have := dm_finite (bath_int b a.time) (bath_nn b)
    have hw : Y i ≤ weighted (P i) v L + weighted (P i) v L * (D * Y i) :=
      renewal_cap (g.renew i) hv0.le hL
    refine ⟨by positivity,le_trans (b := weighted (P i) v L) ?_ ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    rw [← pmass g (bath_int b a.time) (bath_meas b a.inelastic) (bath_nn b) hk i]
    linarith [(hd i).2]
  · intro _
    have hu : Integrable u ν := by simpa using static_pow a.toStatic 1
    rw [← ave_int g hu hv0.le L]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with i
    change Y i = Y i/(1+D*Y i)/(1-D*(Y i/(1+D*Y i)))
    have y : 0 ≤ Y i := weight_nn _ _ _
    rw [show 1-D*(Y i/(1+D*Y i)) = 1/(1+D*Y i) by field_simp; ring]
    field_simp

end Transfer
end
end

/-! Cosine -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

def moment (m : ℝ) (P : Measure ℝ) := ∫ t, |t| ^ m ∂P
def HasMoment (m : ℝ) (P : Measure ℝ) := Integrable (fun t => |t| ^ m) P
def mc (P : Measure ℝ) (s : ℝ) := ∫ t, Real.cos (s*t) ∂P
def dec (P : Measure ℝ) (s : ℝ) := mass P - mc P s
def half (P : Measure ℝ) := (∫ t, t^2 ∂P)/2
def slope (P : Measure ℝ) := half P / mass P ^ 2
def jump (P : Measure ℝ) (s : ℝ) := (mc P s)⁻¹ - (mass P)⁻¹

theorem cosine_id (s t : ℝ) :
    1 - Real.cos (s*t) = s^2 * (t^2 / 2 * Real.sinc (s*t/2)^2) := by
  have h := Real.cos_two_mul' (s*t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  by_cases z : s*t/2 = 0
  · have e : s*t = 0 := by linarith
    rcases mul_eq_zero.mp e with a|a <;> simp [a]
  rw [h, Real.sinc_of_ne_zero z]
  have ht := Real.sin_sq_add_cos_sq (s*t/2)
  have hs : s ≠ 0 := by intro e; simp [e] at z
  have hu : t ≠ 0 := by intro e; simp [e] at z
  rw [show s^2 * (t^2/2*(Real.sin (s*t/2)/(s*t/2))^2) =
    2 * Real.sin (s*t/2)^2 by field_simp]
  linarith

theorem sinc_sq (x : ℝ) : Real.sinc x ^ 2 ≤ 1 := by
  nlinarith [Real.abs_sinc_le_one x, sq_abs (Real.sinc x),abs_nonneg (Real.sinc x)]

theorem cos_power {m : ℝ} (hm : 0 < m) (h2 : m ≤ 2) (x : ℝ) :
    1-Real.cos x ≤ 2 * |x| ^ m := by
  rcases le_total |x| 1 with h|h
  · have p := Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg x) h h2
      (by intro _ hz; norm_num at hz)
    rw [Real.rpow_two,sq_abs] at p
    have e := cosine_id x 1
    rw [mul_one] at e
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (sinc_sq (x / 2)) (sq_nonneg x)]
  · linarith [Real.neg_one_le_cos x,Real.one_le_rpow h hm.le]

variable {Q : Measure ℝ} [IsFiniteMeasure Q]

theorem mc_int (s : ℝ) : Integrable (fun t => Real.cos (s*t)) Q :=
  (integrable_const (1:ℝ)).mono' (by fun_prop)
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

theorem dec_eq (s : ℝ) : dec Q s = ∫ t, 1-Real.cos (s*t) ∂Q :=
  (integral_sub (integrable_const _) (mc_int s)).symm

theorem dec_nn (s : ℝ) : 0 ≤ dec Q s := by
  rw [dec_eq]
  exact integral_nonneg fun _ => sub_nonneg.mpr (Real.cos_le_one _)

theorem dec_bound {m : ℝ} (hm : 0 < m) (h2 : m ≤ 2)
    (hi : HasMoment m Q) {s : ℝ} (hs : 0 < s) :
    dec Q s ≤ 2*s^m*moment m Q := by
  rw [dec_eq,moment, ← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sub_nonneg.mpr (Real.cos_le_one _))
    (Integrable.const_mul hi _)
  filter_upwards with t
  simpa only [abs_mul,abs_of_pos hs,Real.mul_rpow hs.le (abs_nonneg t),mul_assoc]
    using cos_power hm h2 (s*t)

omit [IsFiniteMeasure Q] in
theorem moment_two (hi : HasMoment 2 Q) : Integrable (fun t => t^2) Q := by
  simpa [HasMoment,Real.rpow_two] using hi

theorem dec_limit (hi : HasMoment 2 Q) :
    Tendsto (fun s => dec Q s / s^2) (𝓝[>] 0) (𝓝 (half Q)) := by
  let f := fun s t : ℝ => t^2/2*Real.sinc (s*t/2)^2
  have e : Tendsto (fun s => ∫ t, f s t ∂Q) (𝓝[>] 0) (𝓝 (∫ t, t^2/2 ∂Q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => t^2/2)
    · exact Eventually.of_forall fun s =>
        (show Continuous (f s) by unfold f; fun_prop).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ae_of_all _ fun t => ?_
      unfold f
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (sinc_sq _)
    · exact (moment_two hi).div_const _
    · filter_upwards with t
      have a : Continuous (fun s => f s t) := by unfold f; fun_prop
      have q : f 0 t = t^2/2 := by simp [f]
      rw [← q]
      exact a.continuousWithinAt
  rw [integral_div] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  rw [dec_eq,← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  rw [cosine_id,mul_div_cancel_left₀ _ (by positivity)]

theorem jump_limit (hi : HasMoment 2 Q) (hp : 0 < mass Q) :
    Tendsto (fun s => jump Q s / s^2) (𝓝[>] 0) (𝓝 (slope Q)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have d : Tendsto (dec Q) (𝓝[>] 0) (𝓝 0) := by
    have t := (dec_limit hi).mul (hs.pow 2)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with s h
    exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < s from h).ne')
  have c : Tendsto (mc Q) (𝓝[>] 0) (𝓝 (mass Q)) := by
    simpa [dec] using! d.const_sub (mass Q)
  unfold slope
  rw [sq]
  apply ((dec_limit hi).div (c.mul_const (mass Q)) (by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin,c.eventually (lt_mem_nhds hp)] with s hs hm
  change 0 < s at hs
  simp only [Pi.div_apply,dec,jump]
  field_simp

end Transfer
end
end

/-! Decay -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

def Decay (f : ℝ → ℝ) (g : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1+|t|)^g * f t ≤ C

def UniformMoment {ι : Type} (P : ι → Measure ℝ) (m : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, HasMoment m (P i) ∧ moment m (P i) ≤ C

def PolyTransfer {ι : Type} (K : ℝ → ℝ) (P : ι → Measure ℝ) :=
  ∀ g m : ℝ, 1 ≤ g → 0 < m → m < 2*g-1 → Decay K g → UniformMoment P m

theorem tail_int {p : ℝ} (hp : p < -1) :
    Integrable (fun t : ℝ => (1+|t|)^p) := by
  have a : IntegrableOn (fun t : ℝ => (1+|t|)^p) (Ioi 0) := by
    apply (integrableOn_add_rpow_Ioi_of_lt hp (show (-1:ℝ) < 0 by norm_num)).congr_fun _
      measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx),add_comm]
  have c : IntegrableOn (fun t : ℝ => (1+|t|)^p) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr a
  have b : IntegrableOn (fun t : ℝ => (1+|t|)^p) (Iic 0) := by
    simpa using c.comp_neg
  simpa using b.union a

theorem decay_moment {f : ℝ → ℝ} {g m : ℝ} (hf : Measurable f) (hn : ∀ t, 0 ≤ f t)
    (d : Decay f g) (hm : 0 ≤ m) (hg : m < g-1) : HasMoment m (dm f) := by
  obtain ⟨C,hC,h⟩ := d
  rw [HasMoment,dm_integrable hf hn]
  apply ((tail_int (p := m-g) (by linarith)).mul_const C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards with t
  have p : 0 < 1+|t| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) m) (hn t))]
  calc
    _ ≤ (1+|t|)^m * f t := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg t) (by linarith) hm) (hn t)
    _ = (1+|t|)^(m-g) * ((1+|t|)^g*f t) := by
      rw [← mul_assoc, ← Real.rpow_add p,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h t) (by positivity)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {α g : ℝ} {N K : ℝ → ℝ}

theorem line_start (a : Inelastic μ) (hi : Integrable (fun w => 2/w) μ) :
    Decay (line μ) 1 := by
  refine ⟨μ.real univ + ∫ w, 2/w ∂μ,add_nonneg measureReal_nonneg ?_,fun t => ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [a.positive] with w hw
    positivity
  rw [Real.rpow_one,add_mul, one_mul]
  exact add_le_add (line_bound a t) (first_bound a hi t)

theorem bath_decay (b : Bath μ α N K) (a : Inelastic μ) (d : Decay (line μ) g) :
    Decay K g ∧ Decay N (2*g) := by
  obtain ⟨C,hC,h⟩ := d
  obtain ⟨B,hB,q⟩ := b.quad
  have ha := b.ha
  constructor
  · refine ⟨(α+B*μ.real univ)*C,by positivity,fun t => ?_⟩
    have p : 0 ≤ (1+|t|)^g := by positivity
    have h' : N t ≤ B*μ.real univ*line μ t := by
      rw [mul_assoc]
      apply (q t).trans
      rw [sq]
      gcongr
      · exact line_nn _ _
      · exact line_bound a t
    rw [b.split]
    calc
      _ ≤ (1+|t|)^g * (α*line μ t + B*μ.real univ*line μ t) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h') p
      _ = (α+B*μ.real univ)*((1+|t|)^g*line μ t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h _) (by positivity)
  · refine ⟨B*C^2,by positivity,fun t => ?_⟩
    rw [mul_comm (2:ℝ) g,show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast (by positivity)]
    calc
      _ ≤ ((1+|t|)^g)^2 * (B*line μ t ^ 2) :=
        mul_le_mul_of_nonneg_left (q t) (sq_nonneg _)
      _ = B * ((1+|t|)^g * line μ t)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (by positivity) (line_nn _ _)) (h _) _) hB

theorem decay_from_loss (a : Inelastic μ) (hi : Integrable (fun w => 2/w) μ)
    {q C : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ C)
    (e : ∀ᶠ s in 𝓝[>] (0:ℝ), loss μ s ≤ C*s^q) : Decay (line μ) (1+q) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (lap_cont.continuousOn (s := Icc (0:ℝ) 1))
  have bp := (norm_nonneg (lap 0)).trans (hB _ (left_mem_Icc.mpr zero_le_one))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_inv_atTop_nhdsGT_zero.eventually e)
  let M := max T 1
  have hm : 1 ≤ M := le_max_right _ _
  let p := 1+q
  have hp : 0 ≤ p := by unfold p; positivity
  refine ⟨max ((1+M)^p*μ.real univ) (2^p*(B*C)),le_max_of_le_right (by positivity),fun t => ?_⟩
  rcases le_total |t| M with m|m
  · apply le_max_of_le_left
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hp) (line_bound a t)
      (line_nn _ _) (by positivity)
  apply le_max_of_le_right
  have ht : 0 < |t| := lt_of_lt_of_le zero_lt_one (hm.trans m)
  let s := |t|⁻¹
  have hs : 0 < s := inv_pos.mpr ht
  have h1 : test (scaled μ s) lap ≤ B * (loss μ s/s) := by
    rw [← mass_scaled a hi hs,← integral_const_mul]
    have i := good_scaled a hi hs
    apply integral_mono_ae (test_int i lap_cont) (i.weight.const_mul _)
    filter_upwards [i.range_x,i.nn] with w hw hn
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB _ hw)) hn
  have h2 : test (scaled μ s) lap = |t|^2 * line μ t := by
    rw [line,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [a.positive] with w hw
    change dens s w * lap (coord s w) = _
    rw [lap_coord hw hs,shape]
    unfold dens s
    rw [div_inv_eq_mul,neg_mul]
    field_simp
    ring
  rw [h2] at h1
  have d : loss μ s ≤ C*s^q := hT _ ((le_max_left T 1).trans m)
  have r : |t|^p * line μ t ≤ B*C := by
    have z := h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right d hs.le) bp)
    unfold s at z
    rw [Real.inv_rpow ht.le,div_inv_eq_mul] at z
    unfold p
    rw [Real.rpow_add ht,Real.rpow_one]
    have t1 : 0 < |t|^q := by positivity
    field_simp at z
    linarith
  calc
    _ ≤ (2*|t|)^p * line μ t :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hp) (line_nn _ _)
    _ = 2^p * (|t|^p * line μ t) := by rw [Real.mul_rpow (by norm_num) ht.le,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left r (by positivity)

end Transfer
end
end

/-! Marginal -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

def shift {ι : Type} (N : ℝ → ℝ) (P : ι → Measure ℝ) (s : ℝ) (i : ι) :=
  dec (dm N) s + jump (P i) s

def ProperSign {ι : Type} (P : ι → Measure ℝ) :=
  ∀ i, 0 < mass (P i) → ∀ s : ℝ, 0 < s → 0 < mc (P i) s

theorem jump_safe {x k s : ℝ} {Q : Measure ℝ} [IsFiniteMeasure Q] (hx : 0 < x)
    (hk : 0 ≤ k) (hp : mass Q = x/(1+k*x)) (hc : 0 < mc Q s) :
    0 ≤ jump Q s ∧ x^2*jump Q s/(1+x*jump Q s) ≤ (1+k*x)^2 * dec Q s := by
  have p : 0 < mass Q := hp.symm ▸ (by positivity : 0 < x/(1+k*x))
  have l : mass Q ≤ x := by rw [hp]; exact div_le_self hx.le (le_add_of_nonneg_right (by positivity))
  have hj : 0 ≤ jump Q s := by
    unfold jump
    apply sub_nonneg.mpr
    simpa only [one_div] using one_div_le_one_div_of_le hc
      (show mc Q s ≤ mass Q from sub_nonneg.mp (dec_nn _))
  refine ⟨hj,?_⟩
  have eq : (mass Q)^2 * jump Q s / (1+mass Q*jump Q s) = dec Q s := by
    rw [div_eq_iff (by positivity)]
    unfold jump dec
    field_simp
    ring
  calc
    _ ≤ x^2*jump Q s/(1+mass Q*jump Q s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right l hj))
    _ = _ := by
      rw [← eq, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
        show (1+k*x)*mass Q = x by rw [hp]; field_simp]

theorem split_shift {x d j : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hj : 0 ≤ j) :
    x^2*(d+j)/(1+x*(d+j)) ≤ x^2*d + x^2*j/(1+x*j) := by
  rw [mul_add,add_div]
  exact add_le_add (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; linarith))

theorem shift_estimate {x k U s : ℝ} {Q F : Measure ℝ}
    [IsFiniteMeasure Q] [IsFiniteMeasure F] (hx : x ∈ Icc 0 U) (hk : 0 ≤ k)
    (hp : mass Q = x/(1+k*x)) (hc : 0 < mass Q → 0 < mc Q s) :
    let j := dec F s + jump Q s
    x^2*j/(1+x*j) ≤ U^2*dec F s + (1+k*U)^2*dec Q s := by
  have hu := hx.1.trans hx.2
  have df : 0 ≤ dec F s := dec_nn _
  have dq : 0 ≤ dec Q s := dec_nn _
  rcases hx.1.eq_or_lt with h|h
  · simp only [← h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_div]
    positivity
  obtain ⟨hj,he⟩ := jump_safe h hk hp (hc (by rw [hp]; positivity))
  apply (split_shift h.le df hj).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le hx.2 _) df)
    (he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.2 hk)) _) dq))

omit [IsFiniteMeasure μ] in
theorem critical_floor (a : Dyson μ ν u U α J) (r : loading ν u α = 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      b ≤ α^2*(∫ i, cube α (loss μ s) (u i) ∂ν) := by
  unfold loading at r
  have hp : 0 < α := lt_of_le_of_ne a.nn (by intro e; rw [← e,zero_mul] at r; norm_num at r)
  have ph : 0 < ∫ i, u i ^ 2 ∂ν := (mul_pos_iff_of_pos_left hp).mp (by rw [r]; norm_num)
  have hh := (integral_pos_iff_support_of_nonneg_ae (ae_of_all ν (fun h => sq_nonneg (u h)))
    (static_pow a.toStatic 2)).mp ph
  have b : 0 < α^2 * (∫ i, (u i)^3 ∂ν) := by
    apply mul_pos (by positivity)
    apply (integral_pos_iff_support_of_nonneg_ae
      (a.range_u.mono fun _ hx => pow_nonneg hx.1 3) (static_pow a.toStatic 3)).mpr
    apply hh.trans_le
    apply measure_mono
    intro i hi
    exact pow_ne_zero 3 (fun e => hi (by simp [e]))
  obtain ⟨c,hc,hhc⟩ := exists_between b
  exact ⟨c,hc,((cube_limit a).const_mul (α^2)).eventually
    (le_mem_nhds hhc)⟩

theorem marginal_power {m D : ℝ} (a : Dyson μ ν u U α J)
    (r : loading ν u α = 1) (hm : 0 < m) (hd : 0 ≤ D)
    (bd : ∀ s : ℝ, 0 < s → ∀ᵐ i ∂ν, (u i)^2 * J s i / (1+u i*J s i) ≤ D*s^m) :
    Decay (line μ) (1+m/2) := by
  obtain ⟨c,hc,fl⟩ := critical_floor a r
  refine decay_from_loss a.inelastic a.chi (by positivity)
    (Real.sqrt_nonneg (D/c)) ?_
  filter_upwards [fl,self_mem_nhdsWithin] with s h hs
  change 0 < s at hs
  have hp := loss_pos a.inelastic a.chi hs
  have ha := a.nn
  have upper : (∫ i, remainder α (loss μ s) (u i) (J s i) ∂ν) ≤ D*s^m := by
    have e : (∫ _i : H, D*s^m ∂ν) = D*s^m := by simp
    rw [← e]
    apply integral_mono_of_nonneg _ (integrable_const _)
    · filter_upwards [a.range_u,a.incr s hs,bd s hs] with i hu hj hq
      have ux := hu.1
      apply le_trans _ hq
      unfold remainder
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply le_trans _ (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) ux)
    · filter_upwards [a.range_u,a.incr s hs] with i hu hj
      have ux := hu.1
      unfold remainder
      positivity
  rw [← normal_form a hs,r,sub_self,zero_mul,zero_add] at upper
  have sq : (loss μ s)^2 ≤ D/c*s^m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [upper,mul_le_mul_of_nonneg_left h (sq_nonneg (loss μ s))]
  have pp : 0 ≤ Real.sqrt (D/c)*s^(m/2) := by positivity
  apply le_of_sq_le_sq _ pp
  rw [mul_pow, Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast hs.le]
  norm_num
  simpa using sq

end Transfer
end
end

/-! Boot -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

variable (a : Dyson μ ν u U α (shift N P)) (b : Bath μ α N K)
  (g : Stationary μ ν u K G P) (p : ProperSign P)
  (tr : PolyTransfer K P) (r : loading ν u α = 1)

omit [IsProbabilityMeasure ν] in
include a b g p in
theorem uniform_decrement {m : ℝ} (hm : 0 < m) (h2 : m ≤ 2)
    (q : UniformMoment P m) (n : HasMoment m (dm N)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 < s → ∀ᵐ i ∂ν, (u i)^2 * shift N P s i /
      (1+u i*shift N P s i) ≤ D*s^m := by
  let k := ∫ t, K t
  have hk : 0 ≤ k := integral_nonneg (bath_nn b)
  have := dm_finite b.ni b.nn
  obtain ⟨C,hc,hi⟩ := q
  have hn : 0 ≤ moment m (dm N) := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨U^2*(2*moment m (dm N))+(1+k*U)^2*(2*C),by positivity,fun s hs => ?_⟩
  filter_upwards [a.range_u] with i hu
  have := g.finite i
  have pm := pmass g (bath_int b a.time) (bath_meas b a.inelastic) (bath_nn b) (k := k) rfl i
  apply le_trans (shift_estimate (s := s) (F := dm N) hu hk pm (fun h => p i h s hs))
  have w := dec_bound hm h2 n hs
  have x := (dec_bound hm h2 (hi i).1 hs).trans (mul_le_mul_of_nonneg_left (hi i).2 (by positivity))
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg U),
    mul_le_mul_of_nonneg_left x (sq_nonneg (1+k*U))]

include a b g p tr r in
theorem advance {m γ : ℝ} (hm : 0 < m) (h2 : m ≤ 2) (hγ : 1 ≤ γ) (e : m < 2*γ-1)
    (d : Decay (line μ) γ) : Decay (line μ) (1+m/2) := by
  obtain ⟨dk,dn⟩ := bath_decay b a.inelastic d
  have hi := tr γ m hγ hm e dk
  obtain ⟨C,hc,q⟩ := uniform_decrement a b g p hm h2 hi (decay_moment b.nm b.nn dn hm.le e)
  exact marginal_power a r hm hc q

include a b g p tr r in
theorem bootstrap :
    Decay (line μ) 2 ∧ UniformMoment P 2 ∧ HasMoment 2 (dm N) ∧
    UniformMoment P (5/2) ∧ HasMoment (5/2) (dm N) := by
  have d := line_start a.inelastic a.chi
  have d1 : Decay (line μ) (5/4) := by
    convert advance a b g p tr r (m := 1/2) (by norm_num) (by norm_num)
      le_rfl (by norm_num) d using 1
    norm_num
  have d2 : Decay (line μ) (13/8) := by
    convert advance a b g p tr r (m := 5/4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) d1 using 1
    norm_num
  have d3 : Decay (line μ) 2 := by
    convert advance a b g p tr r (m := 2) (by norm_num) le_rfl
      (by norm_num) (by norm_num) d2 using 1
    norm_num
  obtain ⟨dk,dn⟩ := bath_decay b a.inelastic d3
  exact ⟨d3,tr _ _ (by norm_num) (by norm_num) (by norm_num) dk,
    decay_moment b.nm b.nn dn (by norm_num) (by norm_num),
    tr _ _ (by norm_num) (by norm_num) (by norm_num) dk,
    decay_moment b.nm b.nn dn (by norm_num) (by norm_num)⟩

omit [IsFiniteMeasure μ] [IsProbabilityMeasure ν] in
theorem no_proper_atom (st : Stationary μ ν u K G P) (i : H) (t : ℝ) : P i {t} = 0 := by
  have l : P i ≤ dm (G i) := by
    rw [st.renew i]
    exact Measure.le_add_right le_rfl
  exact ((Measure.absolutelyContinuous_of_le l).trans
    (withDensity_absolutelyContinuous volume _)) (measure_singleton t)

theorem half_pos {Q : Measure ℝ} [IsFiniteMeasure Q] (hi : HasMoment 2 Q)
    (hz : Q {0} = 0) (hm : 0 < mass Q) : 0 < half Q := by
  unfold half
  apply div_pos _ zero_lt_two
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all Q fun t => sq_nonneg t) (moment_two hi)).mpr
  have hq : Q ≠ 0 := by intro h; simp [h,mass] at hm
  apply lt_of_lt_of_le (Measure.measure_univ_pos.mpr hq)
  apply measure_mono_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with t ht
  intro _
  exact pow_ne_zero 2 (show t ≠ 0 from ht)

end Transfer
end
end

/-! Supply -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

variable (a : Dyson μ ν u U α (shift N P)) (b : Bath μ α N K)
  (g : Stationary μ ν u K G P) (p : ProperSign P)
  (tr : PolyTransfer K P) (r : loading ν u α = 1)

include a b g p tr r in
theorem supply :
    Moments ν u (shift N P) (fun i => slope (P i)) (half (dm N)) ∧
    (∀ i, 0 < u i → 0 < slope (P i) ∧
      Tendsto (fun s => jump (P i) s/s^2) (𝓝[>] 0) (𝓝 (slope (P i)))) ∧
    Integrable (fun t => t^2*N t) ∧
    half (dm N) = (∫ t, t^2*N t)/2 := by
  obtain ⟨_,pp,nn,_⟩ := bootstrap a b g p tr r
  have := dm_finite b.ni b.nn
  have ij := (dm_integrable b.nm b.nn _).mp (moment_two nn)
  let k := ∫ t, K t
  have hk : 0 ≤ k := integral_nonneg (bath_nn b)
  have mass_eq := pmass g (bath_int b a.time) (bath_meas b a.inelastic)
    (bath_nn b) (k := k) rfl
  obtain ⟨D,hD,bd⟩ := uniform_decrement a b g p (m := 2) (by norm_num) le_rfl pp nn
  obtain ⟨C,hC,hi⟩ := pp
  have pt (i : H) (hx : 0 < u i) : 0 < slope (P i) ∧
      Tendsto (fun s => jump (P i) s/s^2) (𝓝[>] 0) (𝓝 (slope (P i))) := by
    have := g.finite i
    have hm : 0 < mass (P i) := by rw [mass_eq]; positivity
    exact ⟨div_pos (half_pos (hi i).1 (no_proper_atom g i 0) hm) (by positivity),
      jump_limit (hi i).1 hm⟩
  have hN : 0 ≤ half (dm N) := div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two
  have lead (i : H) (hx : 0 < u i) :
      Tendsto (fun s => shift N P s i/s^2) (𝓝[>] 0) (𝓝 (slope (P i)+half (dm N))) := by
    rw [add_comm]
    simpa only [shift,add_div] using! (dec_limit nn).add (pt i hx).2
  refine ⟨⟨ae_of_all _ (fun i hx => add_pos_of_pos_of_nonneg (pt i hx).1 hN),
    ?_,ae_of_all _ lead,⟨fun _ => D,integrable_const _,?_⟩⟩,pt,ij,?_⟩
  · let f := fun (s : ℝ) (i : H) =>
      if 0 < s then u i^2 * (shift N P s i/s^2) else 0
    have mf (s : ℝ) : AEStronglyMeasurable (f s) ν := by
      unfold f
      by_cases h : 0 < s
      · simp only [if_pos h]
        exact ((a.meas.pow_const 2).mul ((a.measurable s h).div_const _)).aestronglyMeasurable
      · simp only [if_neg h]; exact aestronglyMeasurable_const
    have hme : AEStronglyMeasurable (fun i => u i ^ 2*(slope (P i)+half (dm N))) ν := by
      apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) mf
      filter_upwards [a.range_u] with i hu
      rcases hu.1.eq_or_lt with hx|hx
      · simp [f,← hx]
      apply ((lead i hx).const_mul (u i^2)).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (if_pos (show 0 < s from hs)).symm
    apply (integrable_const ((1+k*U)^2*(C/2) + U^2*half (dm N))).mono' hme
    filter_upwards [a.range_u] with i hu
    have hx := hu.1
    have hU := hx.trans hu.2
    have yy : 0 ≤ half (P i) := div_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_two
    have h0 : 0 ≤ slope (P i) := div_nonneg yy (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg h0 hN)), mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu.2 _) hN)
    rcases hx.eq_or_lt with e|e
    · rw [← e]; simp; positivity
    have hh : half (P i) ≤ C/2 := by
      have := (hi i).2
      simp only [moment,Real.rpow_two,sq_abs] at this
      exact div_le_div_of_nonneg_right this zero_le_two
    rw [slope,mass_eq,show u i ^ 2 * (half (P i)/(u i/(1+k*u i))^2) =
      (1+k*u i)^2 * half (P i) by field_simp]
    gcongr
    exact hu.2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [Real.rpow_two] using bd s hs
  · rw [half,dm_int b.nm b.nn]

end Transfer
end
end

/-! Walk -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

/-- One geometric pair, with either a free mark or a pair of smeared free links.
    The measure lives on sums of nonnegative lengths. -/
def walk (E K S : Measure ℝ) : ℕ → Measure ℝ :=
  Nat.rec (motive := fun _ => Measure ℝ) (S + ((((K ∗ S) ∗ S) ∗ S) ∗ S))
    (fun _ R => (R ∗ K) ∗ E)

theorem walk_zero (E K S : Measure ℝ) : walk E K S 0 =
    S + ((((K ∗ S) ∗ S) ∗ S) ∗ S) := rfl

theorem walk_next (E K S : Measure ℝ) (j : ℕ) :
    walk E K S (j+1) = (walk E K S j ∗ K) ∗ E := rfl

def lengths (f : ℝ → ℝ) := (dm f).map (fun x => |x|)
def free (a t : ℝ) := Real.exp (-a * |t|)
def paths (Γ : ℝ) (K : ℝ → ℝ) :=
  walk (lengths (free (2*Γ))) (lengths K) (lengths (free Γ))

structure Weight (w : ℝ → ℝ) : Prop where
  meas : Measurable w
  nn : ∀ t, 0 ≤ w t
  even : ∀ t, w |t| = w t
  sub : ∀ s t, w (s+t) ≤ w s*w t

def cost (w : ℝ → ℝ) (Q : Measure ℝ) (a : ℝ) :=
  Integrable w Q ∧ (∫ x, w x ∂Q) ≤ a

variable {w f : ℝ → ℝ} {Q R : Measure ℝ} {a b : ℝ}

theorem cost_conv (hw : Weight w) [SFinite Q] [SFinite R] (h : cost w Q a) (k : cost w R b) :
    cost w (Q ∗ R) (a*b) := by
  have i := h.1.mul_prod k.1
  have h1 : 0 ≤ ∫ x, w x ∂Q := integral_nonneg hw.nn
  have h2 : 0 ≤ ∫ x, w x ∂R := integral_nonneg hw.nn
  unfold cost Measure.conv
  rw [integrable_map_measure hw.meas.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hw.meas.aestronglyMeasurable]
  constructor
  · apply i.mono' (hw.meas.comp (by fun_prop)).aestronglyMeasurable
    filter_upwards with p
    change ‖w (p.1+p.2)‖ ≤ w p.1*w p.2
    rw [Real.norm_of_nonneg (hw.nn _)]
    exact hw.sub _ _
  apply le_trans _ (mul_le_mul h.2 k.2 h2 (h1.trans h.2))
  rw [← integral_prod_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => hw.nn _) i
    (ae_of_all _ fun _ => hw.sub _ _)

theorem cost_add (h : cost w Q a) (k : cost w R b) : cost w (Q+R) (a+b) := by
  exact ⟨h.1.add_measure k.1,by rw [integral_add_measure h.1 k.1]; exact add_le_add h.2 k.2⟩

theorem length_cost (hw : Weight w) (m : Measurable f) (n : ∀ t, 0 ≤ f t)
    (h : Integrable (fun t => w t*f t)) (k : (∫ t, w t*f t) ≤ a) : cost w (lengths f) a := by
  unfold cost lengths
  rw [integrable_map_measure hw.meas.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hw.meas.aestronglyMeasurable, dm_int m n]
  simp only [Function.comp_def, hw.even]
  exact ⟨(dm_integrable m n w).mpr h,k⟩

theorem walk_cost {E K S : Measure ℝ} [SFinite E] [SFinite K] [SFinite S]
    (hw : Weight w) {e k r θ : ℝ} (he : cost w E e) (hk : cost w K k) (hs : cost w S r)
    (hθ : k*e ≤ θ) (n : ℕ) : cost w (walk E K S n) ((r + k*r^4)*θ^n) := by
  have hp : 0 ≤ k := (integral_nonneg hw.nn).trans hk.2
  have hr : 0 ≤ r := (integral_nonneg hw.nn).trans hs.2
  have ht : 0 ≤ θ := (mul_nonneg hp ((integral_nonneg hw.nn).trans he.2)).trans hθ
  have walkSF (j : ℕ) : SFinite (walk E K S j) := by
    induction j with
    | zero => rw [walk_zero]; unfold Measure.conv; infer_instance
    | succ j hj => rw [walk_next]; unfold Measure.conv; infer_instance
  have convSF (A B : Measure ℝ) [SFinite A] [SFinite B] : SFinite (A ∗ B) := by
    unfold Measure.conv; infer_instance
  induction n with
  | zero =>
    rw [walk_zero,pow_zero,mul_one,show k*r^4 = k*r*r*r*r by ring]
    exact cost_add hs (cost_conv hw (cost_conv hw (cost_conv hw (cost_conv hw hk hs) hs) hs) hs)
  | succ n ih =>
    have q := cost_conv hw (cost_conv hw ih hk) he
    exact ⟨q.1,q.2.trans (by rw [pow_succ θ n, mul_assoc _ k e, ← mul_assoc _ (θ^n) θ]; gcongr)⟩

theorem geometric {θ : ℝ} (ht : 0 < θ) (lt : θ < 1) (m : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^m * θ^n) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^m*θ^n) 1).mpr (summable_pow_mul_geometric_of_norm_lt_one m
    (show ‖θ‖ < 1 by rw [Real.norm_of_nonneg ht.le]; exact lt))
  apply (h.mul_right θ⁻¹).congr
  intro n
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

end Transfer
end
end

/-! Diagram -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

/-- Endpoint displacement, retained increment, total absolute length after cutting. -/
abbrev Record := ℝ × ℝ × ℝ
def span (n : ℕ) := 3*((n:ℝ)+1)
def localize (n : ℕ) (z : Record) :=
  |z.1| ≤ span n * |z.2.1| ∧ |z.1| ≤ z.2.2 ∧ |z.2.1| ≤ z.2.2
def fee (Γ : ℝ) (K : ℝ → ℝ) (n : ℕ) (z : Record) :=
  1024 * ((n:ℝ)+1)^7 * (free Γ z.2.1 + K z.2.1)
def charge (Γ : ℝ) (K : ℝ → ℝ) (n : ℕ) (M : Measure Record) : Measure ℝ :=
  (M.withDensity (fun z => ENNReal.ofReal (fee Γ K n z))).map Prod.fst

/-- An unweighted domination. The length marginal is bounded by a law built from E, K and the smears.
No moment or exponential test occurs in the definition. -/
def Diagram {ι : Type} (Γ : ℝ) (K : ℝ → ℝ) (P : ι → Measure ℝ) :=
  ∀ i, ∃ M : ℕ → Measure Record,
    (∀ n, (M n).map (fun z => z.2.2) ≤ paths Γ K n) ∧
    (∀ n, ∀ᵐ z ∂M n, localize n z) ∧
    P i ≤ Measure.sum (fun n => charge Γ K n (M n))

def price (θ : ℝ) (m : ℕ) := ∑' n : ℕ, ((n:ℝ)+1)^m * θ^n

theorem price_nn {θ : ℝ} (ht : 0 ≤ θ) (m : ℕ) : 0 ≤ price θ m :=
  tsum_nonneg fun _ => by positivity

variable {K w f : ℝ → ℝ} {Γ C D θ : ℝ} {m : ℕ}

theorem charge_bound {n : ℕ} {M : Measure Record}
    (hK : Measurable K) (k : ∀ t, 0 ≤ K t) (hw : Weight w)
    (hf : Measurable f) (hc : 0 ≤ C)
    (le : M.map (fun z => z.2.2) ≤ paths Γ K n) (loc : ∀ᵐ z ∂M, localize n z)
    (c : cost w (paths Γ K n) (D*θ^n))
    (b : ∀ z, localize n z → fee Γ K n z*f z.1 ≤ C*((n:ℝ)+1)^m*w z.2.2) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂charge Γ K n M ≤
      ENNReal.ofReal (C*D*(((n:ℝ)+1)^m * θ^n)) := by
  have hfm : Measurable (fee Γ K n) := by unfold fee free; fun_prop
  have hfn (z : Record) : 0 ≤ fee Γ K n z := by
    have := k z.2.1
    unfold fee free
    positivity
  rw [charge,lintegral_map hf.ennreal_ofReal measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal
      (show Measurable (fun z : Record => ENNReal.ofReal (f z.1)) from hf.ennreal_ofReal.comp measurable_fst)]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (C*((n:ℝ)+1)^m*w z.2.2) ∂M := by
      apply lintegral_mono_ae
      filter_upwards [loc] with z hz
      simpa only [Pi.mul_apply,Function.comp_apply,ENNReal.ofReal_mul (hfn z)]
        using ENNReal.ofReal_le_ofReal (b z hz)
    _ = ∫⁻ s, ENNReal.ofReal (C*((n:ℝ)+1)^m*w s) ∂M.map (fun z => z.2.2) := by
      have := hw.meas
      rw [lintegral_map (by fun_prop) (by fun_prop)]
    _ ≤ ∫⁻ s, ENNReal.ofReal (C*((n:ℝ)+1)^m*w s) ∂paths Γ K n :=
      lintegral_mono' le le_rfl
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (c.1.const_mul _)
        (ae_of_all _ fun s => mul_nonneg (by positivity) (hw.nn s)),integral_const_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left c.2
        (show 0 ≤ C*((n:ℝ)+1)^m by positivity)).trans_eq (by ring))

theorem diagram_bound {ι : Type} {P : ι → Measure ℝ} (a : Diagram Γ K P)
    (hK : Measurable K) (k : ∀ t, 0 ≤ K t) (hw : Weight w)
    (hf : Measurable f) (nn : ∀ t, 0 ≤ f t) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ht : 0 < θ) (lt : θ < 1)
    (c : ∀ n, cost w (paths Γ K n) (D*θ^n))
    (b : ∀ n z, localize n z → fee Γ K n z*f z.1 ≤ C*((n:ℝ)+1)^m*w z.2.2) (i : ι) :
    cost f (P i) (C*D*price θ m) := by
  obtain ⟨M,le,loc,dom⟩ := a i
  have lim : (∫⁻ t, ENNReal.ofReal (f t) ∂P i) ≤ ENNReal.ofReal (C*D*price θ m) := by
    refine (lintegral_mono' dom le_rfl).trans ?_
    rw [lintegral_sum_measure, price,← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((geometric ht lt m).mul_left _)]
    exact ENNReal.tsum_le_tsum fun n =>
      charge_bound hK k hw hf hc (le n) (loc n) (c n) (b n)
  have fi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (ae_of_all (P i) nn)).mp (ne_of_lt (lim.trans_lt ENNReal.ofReal_lt_top))
  rw [← ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ nn)] at lim
  exact ⟨fi,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (price_nn ht.le _))).mp lim⟩

end Transfer
end
end

/-! Free -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {Γ : ℝ}
theorem free_integral (a : ℝ) (ha : 0 < a) :
    Integrable (free a) ∧ (∫ t, free a t) = 2/a := by
  have e : EqOn (free a) (fun x => Real.exp (a*x)) (Iic 0) := by
    intro t ht
    simp [free,abs_of_nonpos (show t ≤ 0 from ht)]
  have d : EqOn (free a) (fun x => Real.exp (-a*x)) (Ioi 0) := by
    intro t ht
    simp [free,abs_of_pos (show 0 < t from ht)]
  have i : Integrable (free a) := by
    simpa using ((integrableOn_exp_mul_Iic ha 0).congr_fun e.symm measurableSet_Iic).union
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun d.symm measurableSet_Ioi)
  refine ⟨i,?_⟩
  rw [← integral_add_compl measurableSet_Iic i, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic e,setIntegral_congr_fun measurableSet_Ioi d,
    integral_exp_mul_Iic ha, integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  simp
  ring

theorem free_decay (ha : 0 < Γ) (g : ℝ) : Decay (free Γ) g := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero g Γ ha).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := R)).exists_bound_of_continuousOn
    (f := fun x : ℝ => x^g * Real.exp (-Γ*x)) (by
      apply ContinuousOn.mul _ (by fun_prop)
      exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (zero_lt_one.trans_le hx.1)))
  refine ⟨max C 1 * Real.exp Γ,by positivity,fun t => ?_⟩
  rw [free,show -Γ*|t| = -Γ*(1+|t|)+Γ by ring,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_total R (1+|t|) with l|l
  · exact (le_of_lt (hR _ l)).trans (le_max_right _ _)
  · exact (le_abs_self _).trans ((hC _ ⟨by linarith [abs_nonneg t],l⟩).trans (le_max_left _ _))

theorem path_budget {w K : ℝ → ℝ} {e k r θ : ℝ} (ha : 0 < Γ)
    (ik : Integrable K) (nk : ∀ t, 0 ≤ K t) (hw : Weight w)
    (he : cost w (lengths (free (2*Γ))) e) (hk : cost w (lengths K) k)
    (hs : cost w (lengths (free Γ)) r) (hθ : k*e ≤ θ) (n : ℕ) :
    cost w (paths Γ K n) ((r+k*r^4)*θ^n) := by
  have F (a : ℝ) (h : 0 < a) : IsFiniteMeasure (lengths (free a)) := by
    have := dm_finite (free_integral _ h).1 (fun t => (Real.exp_pos _).le)
    unfold lengths
    infer_instance
  have := dm_finite ik nk
  have : IsFiniteMeasure (lengths K) := by unfold lengths; infer_instance
  have := F Γ ha
  have := F (2*Γ) (by positivity)
  exact walk_cost hw he hk hs hθ n

end Transfer
end
end

/-! LocalCap -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {ι : Type} {Γ v L g m : ℝ} {K : ℝ → ℝ} {P : ι → Measure ℝ}

theorem cap_weight (hv : 0 ≤ v) (hl : 0 ≤ L) : Weight (cap v L) :=
  ⟨by unfold cap; fun_prop,fun t => (cap_pos _ _ _).le,by simp [cap],cap_sub hv hl⟩

theorem free_cap {a u : ℝ} (hu : u < a) (hv : 0 ≤ v) (vu : v ≤ u) (hl : 0 ≤ L) :
    cost (cap v L) (lengths (free a)) (2/(a-u)) := by
  have r := free_integral (a-u) (sub_pos.mpr hu)
  have d (t : ℝ) : cap v L t * free a t ≤ free (a-u) t := by
    unfold cap free
    rw [← Real.exp_add,Real.exp_le_exp]
    have h := mul_le_mul vu (min_le_left |t| L) (le_min (abs_nonneg _) hl) (hv.trans vu)
    linarith
  have hn (t : ℝ) : 0 ≤ cap v L t * free a t := by unfold cap free; positivity
  apply length_cost (f := free a) (cap_weight hv hl) (by unfold free; fun_prop) (fun _ => (Real.exp_pos _).le)
  · apply r.1.mono' (Measurable.aestronglyMeasurable (by unfold free cap; fun_prop))
    filter_upwards with t
    rw [Real.norm_of_nonneg (hn t)]
    exact d t
  · exact (integral_mono_of_nonneg (ae_of_all _ hn) r.1 (ae_of_all _ d)).trans_eq r.2

theorem sum_decay (ha : 0 < Γ) (d : Decay K g) :
    Decay (fun t => free Γ t + K t) g := by
  obtain ⟨A,a,f⟩ := free_decay ha g
  obtain ⟨B,b,k⟩ := d
  exact ⟨A+B,add_nonneg a b,fun t => by rw [mul_add]; exact add_le_add (f t) (k t)⟩

theorem local_cap (nk : ∀ t, 0 ≤ K t) (hv : 0 ≤ v) {C : ℝ}
    (d : ∀ t, (1+|t|)^(1:ℝ)*(free Γ t + K t) ≤ C) (n : ℕ) (z : Record)
    (l : localize n z) :
    fee Γ K n z * (cap v L z.1-1) ≤ (3072*v*C)*((n:ℝ)+1)^8*cap v L z.2.2 := by
  have p : 0 ≤ free Γ z.2.1 + K z.2.1 := add_nonneg (Real.exp_pos _).le (nk _)
  have h : |z.2.1| * (free Γ z.2.1 + K z.2.1) ≤ C := by
    have q := d z.2.1
    rw [Real.rpow_one] at q
    exact (mul_le_mul_of_nonneg_right (by linarith : |z.2.1| ≤ 1+|z.2.1|) p).trans q
  have u : cap v L z.1 ≤ cap v L z.2.2 := by
    unfold cap
    gcongr Real.exp (v * min ?_ L)
    exact l.2.1.trans (le_abs_self _)
  have c := cap_pos v L z.1
  have c' := cap_pos v L z.2.2
  unfold fee
  calc
    _ ≤ 1024*((n:ℝ)+1)^7*(free Γ z.2.1 + K z.2.1)*(v*(span n*|z.2.1|)*cap v L z.2.2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (inc_upper hv L z.1).trans (mul_le_mul (mul_le_mul_of_nonneg_left l.1 hv)
        u c.le (by unfold span; positivity))
    _ = (3072*v*(|z.2.1| *(free Γ z.2.1 + K z.2.1)))*((n:ℝ)+1)^8*cap v L z.2.2 := by
      unfold span
      ring
    _ ≤ _ := by gcongr

end Transfer
end
end

/-! Capped -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {ι : Type} {Γ v L g m : ℝ} {K : ℝ → ℝ} {P : ι → Measure ℝ}

theorem diagram_capped (ha : 0 < Γ) (km : Measurable K) (ki : Integrable K)
    (kn : ∀ t, 0 ≤ K t) (pf : ∀ i, IsFiniteMeasure (P i))
    (d : Decay K 1) (a : Diagram Γ K P) : CappedTransfer K P Γ := by
  intro b hb δ hδ
  obtain ⟨C,hC,bd⟩ := sum_decay ha d
  let B := max b 0
  have bp : 0 ≤ B := le_max_right _ _
  have bg : B < Γ := max_lt hb ha
  let u := (Γ-B)/2
  have pu : 0 < u := by unfold u; linarith
  have ug : u < Γ := by unfold u; linarith
  have ue : u < 2*Γ := by linarith
  let e := 2/(2*Γ-u)
  let r := 2/(Γ-u)
  have pe : 0 < e := div_pos zero_lt_two (by linarith)
  have pr : 0 < r := div_pos zero_lt_two (by linarith)
  have be : B*e < 1 := by
    unfold e u
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]
    linarith
  let θ := (1+B*e)/2
  have pt : 0 < θ := by unfold θ; positivity
  have lt : θ < 1 := by unfold θ; linarith
  let D := r+B*r^4
  have pd : 0 ≤ D := by unfold D; positivity
  have ev : ∀ᶠ v : ℝ in 𝓝[>] 0, 3072*v*C*D*price θ 8 < δ := by
    have hc : Continuous (fun v : ℝ => 3072*v*C*D*price θ 8) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hδ)))
  filter_upwards [ev, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds pu),
    self_mem_nhdsWithin] with v sm vu hv
  change 0 < v at hv
  intro L hl kb i
  have := dm_finite ki kn
  have := pf i
  have hw := cap_weight hv.le hl
  have kc : cost (cap v L) (lengths K) B := by
    apply length_cost hw km kn ((dm_integrable km kn _).mp (weight_int _ hv.le _))
    rw [← dm_int km kn]
    exact kb.trans (le_max_left _ _)
  have c : ∀ n, cost (cap v L) (paths Γ K n) (D*θ^n) :=
    path_budget ha ki kn hw (free_cap ue hv.le vu.le hl) kc
      (free_cap ug hv.le vu.le hl) (by unfold θ; linarith)
  have q := diagram_bound (f := fun x => cap v L x-1) a km kn hw
    (hw.meas.sub measurable_const) (fun t => sub_nonneg.mpr (cap_ge hv.le hl t))
    (by positivity : 0 ≤ 3072*v*C) pd pt lt c (local_cap kn hv.le bd) i
  change (∫ t, cap v L t ∂P i) - (∫ _, (1:ℝ) ∂P i) ∈ Icc 0 δ
  rw [← integral_sub (weight_int _ hv.le _) (integrable_const _)]
  exact ⟨integral_nonneg fun t => sub_nonneg.mpr (cap_ge hv.le hl t),q.2.trans sm.le⟩

end Transfer
end
end

/-! Tilt -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {ι : Type} {Γ v L g m : ℝ} {K : ℝ → ℝ} {P : ι → Measure ℝ}

def tilt (p v t : ℝ) := (1+v*|t|)^p
def bill (K : ℝ → ℝ) (p v : ℝ) := ∫ t, tilt p v t * K t
variable {p : ℝ}

theorem tilt_weight (hp : 0 ≤ p) (hv : 0 ≤ v) : Weight (tilt p v) := by
  refine ⟨by unfold tilt; fun_prop,fun t => by unfold tilt; positivity,by simp [tilt],?_⟩
  intro s t
  unfold tilt
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  nlinarith [mul_le_mul_of_nonneg_left (abs_add_le s t) hv,
    mul_nonneg (show 0 ≤ v*|s| by positivity) (show 0 ≤ v*|t| by positivity)]

theorem tilt_one_int (km : Measurable K) (ki : Integrable K) (kn : ∀ t, 0 ≤ K t)
    (d : Decay K g) (hp : p = 0 ∨ p < g-1) :
    Integrable (fun t => tilt p 1 t * K t) := by
  rcases hp with rfl|h
  · simpa [tilt] using ki
  obtain ⟨C,hC,w⟩ := d
  apply ((tail_int (p := p-g) (by linarith)).mul_const C).mono'
    (Measurable.aestronglyMeasurable (by unfold tilt; fun_prop))
  filter_upwards with t
  have pp : 0 < 1+|t| := by positivity
  rw [tilt, one_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (kn _))]
  calc
    _ = (1+|t|)^(p-g)*((1+|t|)^g * K t) := by
      rw [← mul_assoc, ← Real.rpow_add pp, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (w t) (by positivity)

theorem tilt_bound (kn : ∀ t, 0 ≤ K t) (hp : 0 ≤ p) (hv : 0 ≤ v) (vu : v ≤ 1) (t : ℝ) :
    ‖tilt p v t * K t‖ ≤ tilt p 1 t * K t := by
  rw [Real.norm_of_nonneg (mul_nonneg ((tilt_weight hp hv).nn _) (kn _))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right vu (abs_nonneg _)) _) hp) (kn _)

theorem bill_limit (km : Measurable K) (kn : ∀ t, 0 ≤ K t) (hp : 0 ≤ p)
    (i : Integrable (fun t => tilt p 1 t * K t)) :
    Tendsto (bill K p) (𝓝[>] 0) (𝓝 (∫ t, K t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (F := fun v t => tilt p v t * K t)
    _ ?_ ?_ i ?_
  · exact Eventually.of_forall fun v => Measurable.aestronglyMeasurable (by unfold tilt; fun_prop)
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with v hv u
    exact ae_of_all _ (tilt_bound kn hp (le_of_lt hv) u.le)
  · filter_upwards with t
    have z : Tendsto (fun v : ℝ => 1+v*|t|) (𝓝[>] 0) (𝓝 1) := by
      have l : Continuous (fun v : ℝ => 1+v*|t|) := by fun_prop
      simpa using l.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
    simpa [tilt] using (z.rpow_const (Or.inr hp)).mul_const (K t)

theorem bill_cost (km : Measurable K) (kn : ∀ t, 0 ≤ K t) (hp : 0 ≤ p)
    (i : Integrable (fun t => tilt p 1 t * K t)) (hv : 0 ≤ v) (vu : v ≤ 1) :
    cost (tilt p v) (lengths K) (bill K p v) :=
  length_cost (tilt_weight hp hv) km kn
    (i.mono' (((tilt_weight hp hv).meas.mul km).aestronglyMeasurable)
      (ae_of_all _ (tilt_bound kn hp hv vu))) le_rfl

end Transfer
end
end

/-! LocalPower -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {ι : Type} {Γ v L g m : ℝ} {K : ℝ → ℝ} {P : ι → Measure ℝ}

theorem local_power {p C : ℝ} {j : ℕ} (nk : ∀ t, 0 ≤ K t) (hm : 0 < m)
    (hv : 0 < v) (vu : v ≤ 1) (hp : 0 ≤ p) (mp : m ≤ g+p) (mj : m ≤ j)
    (d : ∀ t, (1+|t|)^g*(free Γ t + K t) ≤ C)
    (n : ℕ) (z : Record) (l : localize n z) :
    fee Γ K n z * |z.1|^m ≤ (1024*3^m*(v⁻¹)^p*C)*((n:ℝ)+1)^(7+j)*tilt p v z.2.2 := by
  let A := 1+|z.2.1|
  let B := (n:ℝ)+1
  have ap : 0 < A := by unfold A; positivity
  have ab : 1 ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  have bb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have bp : 0 < B := by linarith
  have nn : 0 ≤ free Γ z.2.1 + K z.2.1 := add_nonneg (Real.exp_pos _).le (nk _)
  have h1 : |z.1|^m ≤ (3:ℝ)^m*B^j*(A^g*((v⁻¹)^p*tilt p v z.2.2)) := by
    have s : |z.1| ≤ 3*B*A := l.1.trans
      (mul_le_mul_of_nonneg_left (by unfold A; linarith) (by unfold span; positivity))
    have t : A ≤ v⁻¹*(1+v*|z.2.2|) := by
      rw [← div_eq_inv_mul,le_div_iff₀ hv]
      unfold A
      nlinarith [mul_le_mul_of_nonneg_left (l.2.2.trans (le_abs_self _)) hv.le]
    apply (Real.rpow_le_rpow (abs_nonneg _) s hm.le).trans
    rw [Real.mul_rpow (by positivity) ap.le,Real.mul_rpow (by norm_num) bp.le]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le bb mj
    · apply (Real.rpow_le_rpow_of_exponent_le ab mp).trans
      rw [Real.rpow_add ap]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Real.mul_rpow (inv_nonneg.mpr hv.le) (by positivity : 0 ≤ 1+v*|z.2.2|),
        tilt] using Real.rpow_le_rpow ap.le t hp
  have w := (tilt_weight hp hv.le).nn z.2.2
  unfold fee
  rw [pow_add]
  calc
    _ ≤ 1024*B^7*(free Γ z.2.1 + K z.2.1)*(3^m*B^j*(A^g*((v⁻¹)^p*tilt p v z.2.2))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1024*3^m*(v⁻¹)^p*(A^g*(free Γ z.2.1 + K z.2.1)))*(B^7*B^j)*tilt p v z.2.2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (d _) (by positivity)) (by positivity)) w

end Transfer
end
end

/-! Polynomial -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {ι : Type} {Γ v L g m : ℝ} {K : ℝ → ℝ} {P : ι → Measure ℝ}

theorem diagram_poly (ha : 0 < Γ) (km : Measurable K) (ki : Integrable K)
    (kn : ∀ t, 0 ≤ K t) (kg : (∫ t, K t) < Γ)
    (a : Diagram Γ K P) : PolyTransfer K P := by
  intro g m hg hm mg d
  obtain ⟨C,hC,bd⟩ := sum_decay ha d
  obtain ⟨j,hj⟩ := exists_nat_gt m
  let p := max (m-g) 0
  have hp : 0 ≤ p := le_max_right _ _
  have mp : m ≤ g+p := by linarith [show m-g ≤ p from le_max_left _ _]
  have up : p = 0 ∨ p < g-1 := by
    rcases le_total (m-g) 0 with h|h
    · exact Or.inl (max_eq_right h)
    rcases h.eq_or_lt with l|l
    · exact Or.inl (max_eq_right l.ge)
    · exact Or.inr (by rw [show p = m-g from max_eq_left h]; linarith)
  have kt := tilt_one_int km ki kn d up
  have fm (x : ℝ) : Measurable (free x) := by unfold free; fun_prop
  have fn (x t : ℝ) : 0 ≤ free x t := (Real.exp_pos _).le
  have ft (x : ℝ) (hx : 0 < x) : Integrable (fun t => tilt p 1 t * free x t) :=
    tilt_one_int (fm x) (free_integral _ hx).1 (fn x)
      (free_decay hx (p+2)) (Or.inr (by linarith))
  have he : 0 < 2*Γ := by positivity
  have t := (bill_limit km kn hp kt).mul (bill_limit (fm _) (fn _) hp (ft _ he))
  have L : (∫ t, K t)*(∫ t, free (2*Γ) t) < 1 := by
    rw [(free_integral _ he).2,← mul_div_assoc,div_lt_iff₀ he]
    linarith
  obtain ⟨v,lt,hv,h1⟩ := ((t.eventually (gt_mem_nhds L)).and
    ((eventually_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)))).exists
  change 0 < v at hv
  have hw := tilt_weight hp hv.le
  let k := bill K p v
  let r := bill (free Γ) p v
  let e := bill (free (2*Γ)) p v
  have kc := bill_cost km kn hp kt hv.le h1.le
  have ec := bill_cost (fm _) (fn _) hp (ft _ he) hv.le h1.le
  have rc := bill_cost (fm _) (fn _) hp (ft _ ha) hv.le h1.le
  have pk : 0 ≤ k := (integral_nonneg hw.nn).trans kc.2
  have pr : 0 ≤ r := (integral_nonneg hw.nn).trans rc.2
  have pe : 0 ≤ e := (integral_nonneg hw.nn).trans ec.2
  change k*e < 1 at lt
  let θ := (1+k*e)/2
  have pt : 0 < θ := by unfold θ; positivity
  have tl : θ < 1 := by unfold θ; linarith
  have q := path_budget ha ki kn hw ec kc rc (by unfold θ; linarith : k*e ≤ θ)
  have hh := diagram_bound (f := fun x => |x|^m) a km kn hw (by fun_prop)
    (fun t => by positivity) (by positivity : 0 ≤ 1024*3^m*(v⁻¹)^p*C)
    (by positivity : 0 ≤ r+k*r^4) pt tl q (local_power kn hm hv h1.le hp mp hj.le bd)
  exact ⟨_,mul_nonneg (by positivity) (price_nn pt.le _),hh⟩

end Transfer
end
end

/-! Exponential -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

theorem free_cos {w : ℝ} (hw : 0 < w) (s : ℝ) :
    (∫ t, Real.cos (s*t)*free w t) = 2*w/(w^2+s^2) := by
  let a : ℂ := (w:ℂ) + s*Complex.I
  let b : ℂ := -(w:ℂ) + s*Complex.I
  have ha : 0 < a.re := by simpa [a]
  have hb : b.re < 0 := by simpa [b]
  have hi : Integrable (fun t => Real.cos (s*t)*free w t) :=
    (free_integral _ hw).1.bdd_mul (by fun_prop)
      (ae_of_all _ fun t => by simpa using Real.abs_cos_le_one (s*t))
  have ea : EqOn (fun t => Real.cos (s*t)*free w t)
      (fun t : ℝ => (Complex.exp (a*t)).re) (Iic 0) := by
    intro t ht
    simp [a,free,abs_of_nonpos (show t ≤ 0 from ht),Complex.exp_re,mul_comm]
  have eb : EqOn (fun t => Real.cos (s*t)*free w t)
      (fun t : ℝ => (Complex.exp (b*t)).re) (Ioi 0) := by
    intro t ht
    simp [b,free,abs_of_pos (show 0 < t from ht),Complex.exp_re,mul_comm]
  rw [← integral_add_compl measurableSet_Iic hi,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic ea,setIntegral_congr_fun measurableSet_Ioi eb]
  have u : (∫ t : ℝ in Iic 0, (Complex.exp (a*t)).re) =
      (∫ t : ℝ in Iic 0, Complex.exp (a*t)).re :=
    integral_re (integrableOn_exp_mul_complex_Iic ha 0)
  have v : (∫ t : ℝ in Ioi 0, (Complex.exp (b*t)).re) =
      (∫ t : ℝ in Ioi 0, Complex.exp (b*t)).re :=
    integral_re (integrableOn_exp_mul_complex_Ioi hb 0)
  rw [u,v,integral_exp_mul_complex_Iic ha,integral_exp_mul_complex_Ioi hb]
  simp [a,b,Complex.div_re,Complex.inv_re,Complex.normSq_apply,sq]
  ring

end Transfer
end
end

/-! Mixture -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
theorem spectral_integral (pos : ∀ᵐ w ∂μ, 0 < w) (i : Integrable (line μ)) :
    Integrable (fun w => 2/w) μ ∧ (∫ t, line μ t) = ∫ w, 2/w ∂μ ∧
    ∀ s : ℝ, (∫ t, Real.cos (s*t)*line μ t) = axis μ s := by
  have hi : Integrable (Function.uncurry free) (μ.prod volume) := by
    apply (integrable_prod_iff' (Measurable.aestronglyMeasurable (by
      unfold Function.uncurry free; fun_prop))).mpr
    constructor
    · filter_upwards with t
      apply (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by
        unfold Function.uncurry free; fun_prop))
      filter_upwards [pos] with w hw
      change ‖free w t‖ ≤ 1
      rw [free, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    · unfold line at i; simpa [line,Function.uncurry,free,Real.norm_of_nonneg (Real.exp_pos _).le] using i
  have e : (fun w => ∫ t, free w t) =ᵐ[μ] (fun w => 2/w) := by
    filter_upwards [pos] with w hw
    exact (free_integral w hw).2
  refine ⟨hi.integral_prod_left.congr e,?_,fun s => ?_⟩
  · exact (integral_integral_swap (f := free) hi).symm.trans (integral_congr_ae e)
  have hi' : Integrable (Function.uncurry (fun w t => Real.cos (s*t)*free w t))
      (μ.prod volume) := hi.bdd_mul (f := fun z : ℝ × ℝ => Real.cos (s*z.2)) (by fun_prop)
        (ae_of_all _ fun z => by simpa using Real.abs_cos_le_one (s*z.2))
  unfold line axis
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap hi').symm.trans ?_
  apply integral_congr_ae
  filter_upwards [pos] with w hw
  exact free_cos hw s

end Transfer
end
end

/-! Fourier -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

def Spectral (f : ℝ → ℝ) :=
  ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0 < w) ∧ f = line σ

variable {f : ℝ → ℝ}
theorem axis_sign (h : Spectral f) (i : Integrable f) (s : ℝ) :
    mc (dm f) s = 0 ∧ (∫ t, f t) = 0 ∨ 0 < mc (dm f) s := by
  obtain ⟨σ,fin,a,rfl⟩ := h
  by_cases b : σ = 0
  · left
    subst σ
    simp [mc,dm,line]
  right
  have H : Inelastic σ := ⟨a,b⟩
  obtain ⟨hi,_,hh⟩ := spectral_integral a i
  rw [mc,dm_int (continuous_line H).measurable (line_nn _),hh]
  apply (integral_pos_iff_support_of_nonneg_ae _ (axis_int H hi s)).mpr
  · have sub : (univ : Set ℝ) ≤ᵐ[σ] Function.support (fun w => 2*w/(w^2+s^2)) := by
      filter_upwards [a] with w hw
      intro _
      change 2*w/(w^2+s^2) ≠ 0
      positivity
    exact (Measure.measure_univ_pos.mpr b).trans_le (measure_mono_ae sub)
  · filter_upwards [a] with w hw
    change 0 ≤ 2*w/(w^2+s^2)
    positivity

theorem spectral_sine (h : Spectral f) (m : Measurable f) (n : ∀ t, 0 ≤ f t) (s : ℝ) :
    (∫ t, Real.sin (s*t) ∂dm f) = 0 := by
  have e (t : ℝ) : f (-t) = f t := by
    obtain ⟨σ,_,_,rfl⟩ := h
    simp [line]
  have r := integral_neg_eq_self (fun t : ℝ => Real.sin (s*t)*f t) volume
  simp only [mul_neg,Real.sin_neg,e,neg_mul,integral_neg] at r
  rw [dm_int m n]
  linarith

theorem conv_cos {R Q : Measure ℝ} [IsFiniteMeasure R] [IsFiniteMeasure Q]
    {s : ℝ} (e : (∫ t, Real.sin (s*t) ∂Q) = 0) :
    mc (R ∗ Q) s = mc R s * mc Q s := by
  have i (M : Measure ℝ) [IsFiniteMeasure M] : Integrable (fun t => Real.sin (s*t)) M :=
    (integrable_const (1:ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  rw [mc,Measure.conv,integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add,Real.cos_add]
  rw [integral_sub ((mc_int (Q := R) s).mul_prod (mc_int s)) ((i R).mul_prod (i Q)),
    integral_prod_mul (fun x => Real.cos (s*x)) (fun x => Real.cos (s*x)),
    integral_prod_mul (fun x => Real.sin (s*x)) (fun x => Real.sin (s*x)),e,mul_zero,sub_zero]
  rfl

end Transfer
end
end

/-! CosRenewal -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

omit [IsProbabilityMeasure ν] [IsFiniteMeasure μ] in
theorem proper_cos (g : Stationary μ ν u K G P) (gi : ∀ i, Spectral (G i))
    (sk : Spectral K) (ki : Integrable K) (km : Measurable K) (kn : ∀ t, 0 ≤ K t)
    (i : H) (s : ℝ) :
    mc (P i) s = mc (dm (G i)) s / (1 + mc (dm K) s * mc (dm (G i)) s) := by
  have gm : Measurable (G i) := g.joint.comp (measurable_const.prodMk measurable_id)
  have := g.finite i
  have := dm_finite ki kn
  have := dm_finite (g.gi i) (g.nn i)
  have : IsFiniteMeasure (P i ∗ dm K) := by unfold Measure.conv; infer_instance
  have : IsFiniteMeasure ((P i ∗ dm K) ∗ dm (G i)) := by unfold Measure.conv; infer_instance
  have k0 : 0 ≤ mc (dm K) s := (axis_sign sk ki s).elim (fun e => e.1.ge) le_of_lt
  have h0 : 0 ≤ mc (dm (G i)) s :=
    (axis_sign (gi i) (g.gi i) s).elim (fun e => e.1.ge) le_of_lt
  have add (A B : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B] :
      mc (A+B) s = mc A s + mc B s := integral_add_measure (mc_int s) (mc_int s)
  have h := congrArg (fun R => mc R s) (g.renew i)
  rw [← Measure.conv_assoc,add,conv_cos (spectral_sine (gi i) gm (g.nn i) s),
    conv_cos (spectral_sine sk km kn s)] at h
  rw [eq_div_iff (by positivity)]
  linarith

omit [IsProbabilityMeasure ν] [IsFiniteMeasure μ] in
theorem proper_sign (g : Stationary μ ν u K G P) (gi : ∀ i, Spectral (G i))
    (sk : Spectral K) (ki : Integrable K) (km : Measurable K) (kn : ∀ t, 0 ≤ K t) :
    ProperSign P := by
  intro i hi s _
  rw [proper_cos g gi sk ki km kn]
  have k0 : 0 ≤ mc (dm K) s := (axis_sign sk ki s).elim (fun e => e.1.ge) le_of_lt
  rcases axis_sign (gi i) (g.gi i) s with e|e
  · rw [pmass g ki km kn rfl,← g.atZero,e.2,zero_div] at hi
    exact False.elim ((lt_irrefl _) hi)
  · positivity

omit [IsFiniteMeasure μ] in
theorem cos_average (g : Stationary μ ν u K G P) (ui : Integrable u ν) (s : ℝ) :
    (∫ i, mc (dm (G i)) s ∂ν) = ∫ t, Real.cos (s*t)*line μ t := by
  have a : Integrable (Function.uncurry G) (ν.prod volume) := by
    apply (integrable_prod_iff g.joint.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ g.gi,ui.congr ?_⟩
    filter_upwards with i
    change u i = ∫ t, ‖G i t‖
    simp only [Real.norm_of_nonneg (g.nn _ _),g.atZero]
  have b : Integrable (Function.uncurry (fun i t => Real.cos (s*t)*G i t)) (ν.prod volume) :=
    a.bdd_mul (f := fun p : H × ℝ => Real.cos (s*p.2)) (by fun_prop)
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have gm (i : H) : Measurable (G i) := g.joint.comp (measurable_const.prodMk measurable_id)
  unfold mc
  simp_rw [fun i => dm_int (gm i) (g.nn i)]
  rw [integral_integral_swap b]
  simp_rw [integral_const_mul,g.mean]

end Transfer
end
end

/-! Static -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

omit [IsFiniteMeasure μ] in
theorem make_static (g : Stationary μ ν u K G P) (hu : 0 ≤ U) (bd : ∀ᵐ i ∂ν, u i ≤ U) :
    Static μ ν u U ∧ Integrable u ν := by
  have um : Measurable u := by
    rw [← funext g.atZero]
    exact g.joint.stronglyMeasurable.integral_prod_right.measurable
  have un (i : H) : 0 ≤ u i := by rw [← g.atZero]; exact integral_nonneg (g.nn i)
  have ui : Integrable u ν := by
    apply (integrable_const U).mono' um.aestronglyMeasurable
    filter_upwards [bd] with i hi
    rwa [Real.norm_of_nonneg (un i)]
  have a : Integrable (Function.uncurry G) (ν.prod volume) := by
    apply (integrable_prod_iff g.joint.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ g.gi,ui.congr ?_⟩
    filter_upwards with i
    change u i = ∫ t, ‖G i t‖
    simp only [Real.norm_of_nonneg (g.nn _ _),g.atZero]
  refine ⟨⟨hu,um,bd.mono fun i h => ⟨un i,h⟩,?_,?_⟩,ui⟩
  · rw [← funext g.mean]
    exact a.integral_prod_right
  · rw [← funext g.mean,← funext g.atZero]
    exact (integral_integral_swap a).symm

theorem dec_bath (a : Inelastic μ) (ti : Integrable (line μ))
    (b : Bath μ α N K) (s : ℝ) :
    (∫ t, K t) - mc (dm K) s = α * loss μ s + dec (dm N) s := by
  obtain ⟨_,ch,ax⟩ := spectral_integral a.positive ti
  have h {f : ℝ → ℝ} (i : Integrable f) : Integrable (fun t => Real.cos (s*t)*f t) :=
    i.bdd_mul (f := fun t => Real.cos (s*t)) (by fun_prop) (ae_of_all _ fun t => by simpa using Real.abs_cos_le_one (s*t))
  rw [mc,dm_int (bath_meas b a) (bath_nn b),dec,mass,dm_int b.nm b.nn,mc,dm_int b.nm b.nn,
    loss,← ch,← ax,funext b.split]
  simp only [one_mul,mul_add, mul_left_comm (Real.cos _) α]
  rw [integral_add (ti.const_mul _) b.ni,integral_add ((h ti).const_mul _) (h b.ni),
    integral_const_mul,integral_const_mul]
  ring

theorem subtraction {x y p q k f d j : ℝ} (hy : 0 < y) (hx : 0 < x)
    (ep : p = x/(1+k*x)) (eq : q = y/(1+f*y))
    (ed : k-f = d) (ej : j = q⁻¹-p⁻¹) :
    x/(1+x*(d+j)) = y := by
  have r : p⁻¹ = (1+k*x)/x := by rw [ep,inv_div]
  have t : q⁻¹ = (1+f*y)/y := by rw [eq,inv_div]
  have w : 1+x*(d+j) = x/y := by
    rw [ej,r,t,← ed]
    field_simp
    ring
  rw [w]
  field_simp

end Transfer
end
end

/-! RealAxis -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

theorem make_dyson (a : Inelastic μ) (g : Stationary μ ν u K G P)
    (b : Bath μ α N K) (gi : ∀ i, Spectral (G i)) (sk : Spectral K)
    (hu : 0 ≤ U) (bd : ∀ᵐ i ∂ν, u i ≤ U) :
    Dyson μ ν u U α (shift N P) := by
  obtain ⟨st,ui⟩ := make_static g hu bd
  have ki := bath_int b st.time
  have km := bath_meas b a
  have kn := bath_nn b
  have kp : 0 ≤ ∫ t, K t := integral_nonneg kn
  have hq := proper_cos g gi sk ki km kn
  have hp := pmass g ki km kn rfl
  have hpos := proper_sign g gi sk ki km kn
  obtain ⟨chi,ch,ax⟩ := spectral_integral a.positive st.time
  have u0 (i : H) : 0 ≤ u i := by rw [← g.atZero]; exact integral_nonneg (g.nn i)
  have gu (i : H) (s : ℝ) : mc (dm (G i)) s ≤ u i := by
    have gm : Measurable (G i) := g.joint.comp (measurable_const.prodMk measurable_id)
    have := dm_finite (g.gi i) (g.nn i)
    have r : mc (dm (G i)) s ≤ mass (dm (G i)) := sub_nonneg.mp (dec_nn _)
    rw [mass,dm_int gm (g.nn i)] at r
    simpa only [one_mul,g.atZero] using r
  refine ⟨st,a,chi,ch.symm.trans st.mean,b.ha,?_,?_,?_⟩
  · intro s _
    have m : Measurable (fun i => mc (dm (G i)) s) := by
      have gm (i : H) : Measurable (G i) := g.joint.comp (measurable_const.prodMk measurable_id)
      unfold mc
      simp_rw [fun i => dm_int (gm i) (g.nn i)]
      exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
        (f := fun i t => Real.cos (s*t)*G i t)
        ((show Measurable (fun p : H × ℝ => Real.cos (s*p.2)) by fun_prop).mul
          g.joint).stronglyMeasurable)
    have um := st.meas
    unfold shift jump
    simp_rw [hp,fun i => hq i s]
    fun_prop
  · intro s hs
    have := dm_finite b.ni b.nn
    apply ae_of_all
    intro i
    have := g.finite i
    apply add_nonneg (dec_nn _)
    rcases (u0 i).eq_or_lt with z|h
    · have zz : mc (dm (G i)) s = 0 := by
        rcases axis_sign (gi i) (g.gi i) s with r|r
        · exact r.1
        · linarith [gu i s]
      simp [jump,hq,zz,hp,← z]
    · exact (jump_safe h kp (hp i) (hpos i (by rw [hp]; positivity) s hs)).1
  · intro s _
    rw [← ax,← cos_average g ui]
    apply integral_congr_ae
    apply ae_of_all
    intro i
    rcases axis_sign (gi i) (g.gi i) s with r|r
    · have z := (g.atZero i).symm.trans r.2
      simp [resp,z,r.1]
    · symm
      dsimp only [resp,shift]
      rw [← add_assoc]
      exact subtraction r (r.trans_le (gu i s)) (hp i) (hq i s) (dec_bath a st.time b s) rfl

end Transfer
end
end

/-! Join -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

omit [IsFiniteMeasure μ] [IsProbabilityMeasure ν] in
theorem full_moment (g : Stationary μ ν u K G P) (bd : ∀ i, u i ≤ U) (hU : 0 ≤ U)
    {m : ℝ} (h : UniformMoment P m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, cost (fun t => 1+|t|^m) (P i) C := by
  obtain ⟨M,m0,mh⟩ := h
  refine ⟨U+M,add_nonneg hU m0,fun i => ?_⟩
  have := g.finite i
  have p : P i ≤ dm (G i) := by rw [g.renew]; exact Measure.le_add_right le_rfl
  have := dm_finite (g.gi i) (g.nn i)
  have hi : (∫ _, (1:ℝ) ∂P i) ≤ ∫ _, (1:ℝ) ∂dm (G i) :=
    integral_mono_measure p (ae_of_all _ fun _ => zero_le_one) (integrable_const _)
  have gm : Measurable (G i) := g.joint.comp (measurable_const.prodMk measurable_id)
  rw [dm_int gm (g.nn i)] at hi
  simp only [one_mul,g.atZero] at hi
  exact ⟨(integrable_const _).add (mh i).1,by
    rw [integral_add (integrable_const _) (mh i).1]
    exact add_le_add (hi.trans (bd i)) (mh i).2⟩

theorem line_inputs (a : Inelastic μ) (g : Stationary μ ν u K G P)
    (b : Bath μ α N K) (gi : ∀ i, Spectral (G i)) (sk : Spectral K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (bd : ∀ i, u i ≤ (Γ-(∫ t, K t))⁻¹) (row : Diagram Γ K P) :
    Dyson μ ν u (Γ-(∫ t, K t))⁻¹ α (shift N P) ∧
    (∀ g m : ℝ, 1 ≤ g → 0 < m → m < 2*g-1 → Decay K g →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, cost (fun t => 1+|t|^m) (P i) C) ∧
    CappedTransfer K P Γ ∧ Trial μ ν u (∫ t, K t) α ∧
    (loading ν u α = 1 →
      Moments ν u (shift N P) (fun i => slope (P i)) (half (dm N)) ∧
      (∀ i, 0 < u i → 0 < slope (P i) ∧
        Tendsto (fun s => jump (P i) s/s^2) (𝓝[>] 0) (𝓝 (slope (P i)))) ∧
      Integrable (fun t => t^2*N t) ∧ half (dm N) = (∫ t, t^2*N t)/2 ∧
      UniformMoment P 2 ∧ UniformMoment P (5/2)) := by
  have hU := (inv_pos.mpr (sub_pos.mpr kg)).le
  have d := make_dyson a g b gi sk hU (ae_of_all _ bd)
  have ki := bath_int b d.time
  have km := bath_meas b a
  have kn := bath_nn b
  have p := proper_sign g gi sk ki km kn
  have pt := diagram_poly ha km ki kn kg row
  have ct := diagram_capped ha km ki kn g.finite (bath_decay b a (line_start a d.chi)).1 row
  refine ⟨d, fun _ _ x y z e => full_moment g bd hU (pt _ _ x y z e),
    ct,trial_from_line d b g rfl kg ct,fun r => ?_⟩
  obtain ⟨A,l,h,e⟩ := supply d b g p pt r
  obtain ⟨_,m,_,w,_⟩ := bootstrap d b g p pt r
  exact ⟨A,l,h,e,m,w⟩

end Transfer
end
end

/-! Apply -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

theorem from_line_and_diagram
    {F : ℂ → H → ℂ} {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ) (g : Stationary μ ν u K G P)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (bd : ∀ i, u i ≤ (Γ-(∫ t, K t))⁻¹)
    (complexAxis : 0 < α → Channel μ α ν F) (row : Diagram Γ K P) :
    loading ν u α ≤ 1 ∧ μ {0} = 0 ∧
    (loading ν u α < 1 → Gap μ ∧ ExpMoment μ) ∧
    (0 < α →
      (∀ z : ℂ, 0 < z.im → (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖response μ z‖ ≤ 1/Real.sqrt α) ∧
      μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
      μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
      (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α))) ∧
      ∀ w : ℝ, μ {w} = 0) ∧
    (loading ν u α = 1 →
      let B := coefficient ν u (fun i => slope (P i)) (half (dm N)) α
      0 < B ∧
      Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi))) := by
  have st := (make_static g (inv_pos.mpr (sub_pos.mpr kg)).le (ae_of_all _ bd)).1
  have b := poly_bath a st.time hα I c j hc hj hn hk
  obtain ⟨d,_,_,t,m⟩ := line_inputs a g b gi sk ha kg bd row
  exact analytic_branches d (integral_nonneg (bath_nn b)) complexAxis
    (fun _ => t) (fun r => (m r).1)

end Transfer
end
end

/-! Resolvent -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

/-- Finite response renewal on the constant subspace. Multiplication is ordered. -/
theorem finite_renewal {A : Type*} [Ring A] (C T K D M X : A)
    (idemp : D*D = D) (comm : D*K = K*D) (fixed : T*D = D)
    (left : M*(1-K*T*(1-D)*C) = 1) (solve : (1-K*T*C)*X = D) :
    D*C*X = D*C*M*D + D*C*M*D*K*(D*C*X) := by
  have e : (1-K*T*(1-D)*C)*X = D + K*D*C*X := by
    calc
      _ = (1-K*T*C)*X + K*(T*D)*C*X := by noncomm_ring
      _ = _ := by rw [solve,fixed]
  have r := congrArg (fun z => M*z) e
  change M*((1-K*T*(1-D)*C)*X) = M*(D+K*D*C*X) at r
  rw [← mul_assoc,left,one_mul,mul_add] at r
  have t : D*K*D = K*D := by rw [comm,mul_assoc,idemp]
  calc
    _ = D*C*(M*D+M*(K*D*C*X)) := congrArg (fun z => D*C*z) r
    _ = D*C*M*D+D*C*M*(K*D)*C*X := by noncomm_ring
    _ = _ := by rw [← t]; noncomm_ring

end Transfer
end
end

/-! Interval -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
def pref (I : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, I i
def residual (I : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (j : ℕ) :=
  I j + ∑ i ∈ range j, I i * F (i+1) j

structure Blocks (F : ℕ → ℕ → ℝ) (I : ℕ → ℝ) : Prop where
  eqn : ∀ j, residual I F j = F 0 j
  empty : ∀ j, F (j+1) j = 1
  nn : ∀ j, 0 ≤ F 0 j
  drop : ∀ i j, i ≤ j → F i j ≤ F (i+1) j

variable {F : ℕ → ℕ → ℝ} {I : ℕ → ℝ}

theorem abel (I f : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ range j, I i * f i) +
    (∑ i ∈ range j, pref I (i+1) * (f (i+1)-f i)) = pref I j*f j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [sum_range_succ,sum_range_succ,
      show pref I (j+1) = pref I j + I j from sum_range_succ _ _]
    linarith

theorem interval_weights (b : Blocks F I) (j : ℕ) :
    (∑ i ∈ range j, (F (i+2) j-F (i+1) j)) = 1-F 1 j ∧
    ∀ i ∈ range j, 0 ≤ F (i+2) j-F (i+1) j := by
  constructor
  · simpa only [b.empty] using sum_range_sub (fun i => F (i+1) j) j
  · exact fun i hi => sub_nonneg.mpr (b.drop _ _ (mem_range.mp hi))

theorem pref_eq (b : Blocks F I) (J : ℕ → ℝ) (j : ℕ) :
    pref J (j+1) = residual J F j +
      ∑ i ∈ range j, pref J (i+1)*(F (i+2) j-F (i+1) j) := by
  have t := abel J (fun i => F (i+1) j) j
  rw [b.empty,mul_one] at t
  rw [show pref J (j+1) = pref J j+J j from sum_range_succ _ _,residual]
  linarith

theorem pref_unit (b : Blocks F I) (n : ℕ) : pref I n ∈ Set.Icc (0:ℝ) 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pref]
    | succ j =>
      rw [pref_eq b,b.eqn]
      obtain ⟨tel,p⟩ := interval_weights b j
      constructor
      · apply add_nonneg (b.nn _)
        exact sum_nonneg fun i hi =>
          mul_nonneg (ih (i+1) (Nat.succ_lt_succ (mem_range.mp hi))).1 (p i hi)
      · have l := b.drop 0 j (Nat.zero_le _)
        calc
          _ ≤ F 0 j + ∑ i ∈ range j, (F (i+2) j-F (i+1) j) := by
            apply add_le_add_right
            exact sum_le_sum fun i hi => mul_le_of_le_one_left (p i hi)
              (ih (i+1) (Nat.succ_lt_succ (mem_range.mp hi))).2
          _ ≤ _ := by rw [tel]; linarith

theorem interval_unit (b : Blocks F I) (j : ℕ) : |I j| ≤ 1 := by
  have a := pref_unit b (j+1)
  rw [show pref I (j+1) = pref I j + I j from sum_range_succ _ _] at a
  have c := pref_unit b j
  exact abs_le.mpr ⟨by linarith [a.1,c.2],by linarith [a.2,c.1]⟩

end Transfer
end
end

/-! Stability -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {F : ℕ → ℕ → ℝ} {I : ℕ → ℝ} {k n : ℕ} {ε : ℝ}

theorem residual_bound (b : Blocks F I) (J : ℕ → ℝ)
    (ep : 0 ≤ ε) (hh : ∀ j < n, |residual J F j| ≤ ε) :
    |pref J n| ≤ n*ε := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pref]
    | succ j =>
      rw [pref_eq b]
      obtain ⟨tel,p⟩ := interval_weights b j
      have f : 0 ≤ F 1 j := (b.nn j).trans (b.drop 0 j (Nat.zero_le _))
      apply (abs_add_le _ _).trans
      calc
        _ ≤ ε + ∑ i ∈ range j, (j*ε)*(F (i+2) j-F (i+1) j) := by
          apply add_le_add (hh _ (Nat.lt_succ_self j))
          apply (abs_sum_le_sum_abs _ _).trans
          apply sum_le_sum
          intro i hi
          have l := mem_range.mp hi
          have t : i+1 < j+1 := by omega
          rw [abs_mul,abs_of_nonneg (p i hi)]
          apply mul_le_mul_of_nonneg_right _ (p i hi)
          apply (ih _ t fun a h => hh a (h.trans t)).trans
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast l : (↑(i+1) : ℝ) ≤ j) ep
        _ ≤ _ := by
          rw [← Finset.mul_sum,tel,Nat.cast_succ]
          nlinarith [mul_nonneg (show 0 ≤ j*ε by positivity) f]

def cutTail (k : ℕ) (I : ℕ → ℝ) (i : ℕ) := if i < k then 0 else I i

theorem cut_residual (b : Blocks F I) (hk : 0 < k) (ep : 0 ≤ ε)
    (cross : ∀ i j, i < k → k ≤ j → j ≤ n → |F i j - F i (k-1)*F k j| ≤ ε)
    (j : ℕ) (hj : j ≤ n) : |residual (cutTail k I) F j| ≤ ((k:ℝ)+1)*ε := by
  by_cases kj : j < k
  · rw [residual,cutTail,if_pos kj,sum_eq_zero (fun i hi => by
      rw [cutTail,if_pos ((mem_range.mp hi).trans kj),zero_mul]),add_zero,abs_zero]
    positivity
  have lk := le_of_not_gt kj
  have a : residual (cutTail k I) F j = F 0 j - ∑ i ∈ range k, I i*F (i+1) j := by
    rw [← b.eqn,residual,residual,cutTail,if_neg kj,
      ← sum_range_add_sum_Ico _ lk,← sum_range_add_sum_Ico (fun i => I i*F (i+1) j) lk]
    rw [sum_eq_zero (s := range k) (f := fun i => cutTail k I i*F (i+1) j)
      (fun i hi => by rw [cutTail,if_pos (mem_range.mp hi),zero_mul])]
    have t : (∑ i ∈ Finset.Ico k j, cutTail k I i*F (i+1) j) =
        ∑ i ∈ Finset.Ico k j, I i*F (i+1) j := by
      exact sum_congr rfl fun i hi => by rw [cutTail,if_neg (not_lt.mpr (mem_Ico.mp hi).1)]
    rw [t]
    ring
  have c : (∑ i ∈ range k, I i * F (i+1) (k-1)) = F 0 (k-1) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one,sum_range_succ,b.empty,mul_one,add_comm]
    exact b.eqn l
  have e : residual (cutTail k I) F j =
      (F 0 j - F 0 (k-1)*F k j) -
       ∑ i ∈ range k, I i*(F (i+1) j - F (i+1) (k-1)*F k j) := by
    simp_rw [mul_sub,← mul_assoc]
    rw [sum_sub_distrib,← Finset.sum_mul,c,a]
    ring
  rw [e,add_mul,one_mul,add_comm ((k:ℝ)*ε)]
  apply (abs_sub _ _).trans
  apply add_le_add (cross _ j hk lk hj)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range k, ε := by
      apply sum_le_sum
      intro i hi
      have l := mem_range.mp hi
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (interval_unit b i)).trans
      by_cases u : i+1 < k
      · exact cross _ j u lk hj
      have q : i+1 = k := by omega
      have h : F k (k-1) = 1 := by simpa [Nat.sub_add_cancel hk] using b.empty (k-1)
      rw [q,h,one_mul,sub_self,abs_zero]
      exact ep
    _ = _ := by simp

end Transfer
end
end

/-! Cut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {F : ℕ → ℕ → ℝ} {I : ℕ → ℝ} {k n : ℕ} {ε : ℝ}

theorem cut_bound (b : Blocks F I) (hk : 0 < k) (kn : k ≤ n) (ep : 0 ≤ ε)
    (cross : ∀ i j, i < k → k ≤ j → j ≤ n → |F i j - F i (k-1)*F k j| ≤ ε) :
    |I n| ≤ 2*((n:ℝ)+1)^2*ε := by
  let J := cutTail k I
  have r := cut_residual b hk ep cross
  have a := residual_bound (n := n+1) b J (by positivity : 0 ≤ ((k:ℝ)+1)*ε)
    (fun j l => r j (by omega))
  have d := residual_bound (n := n) b J (by positivity : 0 ≤ ((k:ℝ)+1)*ε)
    (fun j l => r j l.le)
  have e : I n = pref J (n+1)-pref J n := by
    rw [pref,pref,sum_range_succ,add_sub_cancel_left]
    exact (if_neg (not_lt.mpr kn)).symm
  rw [e]
  apply (abs_sub _ _).trans
  apply (add_le_add a d).trans
  rw [Nat.cast_succ,← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ep
  have q : (k:ℝ) ≤ n := by exact_mod_cast kn
  nlinarith [show (0:ℝ) ≤ n by positivity]

theorem exact_cut (b : Blocks F I) (hk : 0 < k) (kn : k ≤ n)
    (cross : ∀ i j, i < k → k ≤ j → j ≤ n → F i j = F i (k-1)*F k j) :
    I n = 0 := by
  have t := cut_bound b hk kn (le_refl (0:ℝ)) (fun i j l h u => by simp [cross i j l h u])
  simpa using t

end Transfer
end
end

/-! Links -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {A : ℕ → Ω → ℝ} {I : ℕ → ℝ} {n k : ℕ} {ε : ℝ}

def linkProduct (A : ℕ → Ω → ℝ) (i j : ℕ) (x : Ω) :=
  ∏ t ∈ Finset.Ico i (j+1), A t x

def blocksOf (ρ : Measure Ω) (A : ℕ → Ω → ℝ) (i j : ℕ) :=
  ∫ x, linkProduct A i j x ∂ρ

theorem link_blocks (m : ∀ t, Measurable (A t))
    (r : ∀ t x, A t x ∈ Set.Icc (0:ℝ) 1)
    (e : ∀ j, residual I (blocksOf ρ A) j = blocksOf ρ A 0 j) :
    Blocks (blocksOf ρ A) I := by
  have p (i j : ℕ) (x : Ω) : 0 ≤ linkProduct A i j x :=
    Finset.prod_nonneg fun t _ => (r t x).1
  have h (i j : ℕ) : Integrable (linkProduct A i j) ρ := by
    apply (integrable_const (1:ℝ)).mono'
      (Measurable.aestronglyMeasurable (by unfold linkProduct; fun_prop))
    filter_upwards with x
    rw [Real.norm_of_nonneg (p i j x)]
    exact prod_le_one₀ (fun t _ => (r t x).1) (fun t _ => (r t x).2)
  refine ⟨e,fun j => by simp [blocksOf,linkProduct],fun j => integral_nonneg (p _ _),?_⟩
  intro i j _
  apply integral_mono (h _ _) (h _ _)
  intro x
  exact prod_le_prod_of_subset_of_le_one₀
    (Finset.Ico_subset_Ico (Nat.le_succ i) le_rfl)
    (fun t _ => (r t x).1) (fun t _ _ => (r t x).2)

theorem covariance_cut (m : ∀ t, Measurable (A t)) (r : ∀ t x, A t x ∈ Set.Icc (0:ℝ) 1)
    (e : ∀ j, residual I (blocksOf ρ A) j = blocksOf ρ A 0 j)
    (hk : 0 < k) (kn : k ≤ n) (ep : 0 ≤ ε)
    (cov : ∀ i j, i < k → k ≤ j → j ≤ n →
      |(∫ x, linkProduct A i (k-1) x * linkProduct A k j x ∂ρ) -
        blocksOf ρ A i (k-1) * blocksOf ρ A k j| ≤ ε) :
    |I n| ≤ min 1 (2*((n:ℝ)+1)^2*ε) := by
  have b := link_blocks m r e
  apply le_min (interval_unit b n)
  apply cut_bound b hk kn ep
  intro i j l u t
  have q (x : Ω) : linkProduct A i (k-1) x * linkProduct A k j x = linkProduct A i j x := by
    unfold linkProduct
    rw [Nat.sub_add_cancel hk,Finset.prod_Ico_consecutive _ l.le (by omega)]
  simpa only [q,blocksOf] using cov i j l u t

end Transfer
end
end

/-! Operators -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- X is the prefix with centered transition operators, H the uncentered suffix.
    The rank-one projection D implements constant expectation. -/
structure Clocks (φ : R →ₗ[ℝ] ℝ) (D : R) (T A X : ℕ → R) (H : ℕ → ℕ → R) : Prop where
  split : ∀ B C, φ (B*D*C) = φ B * φ C
  init : X 0 = A 0
  centered : ∀ i, X (i+1) = X i * (T i-D) * A (i+1)
  last : ∀ j, H j j = 1
  suffix : ∀ i j, i < j → H i j = T i * A (i+1) * H (i+1) j

theorem clock_recurrence {φ : R →ₗ[ℝ] ℝ} {D : R} {T A X : ℕ → R} {H : ℕ → ℕ → R}
    (h : Clocks φ D T A X H) (j : ℕ) :
    residual (fun i => φ (X i)) (fun i l => φ (A i * H i l)) j = φ (A 0*H 0 j) := by
  have t (i : ℕ) (hi : i ∈ range j) :
      φ (X i) * φ (A (i+1)*H (i+1) j) = φ (X i*H i j)-φ (X (i+1)*H (i+1) j) := by
    rw [← h.split,← map_sub,h.suffix i j (mem_range.mp hi),h.centered]
    congr 1
    noncomm_ring
  unfold residual
  rw [sum_congr rfl t]
  have u := sum_range_sub (fun i => φ (X i*H i j)) j
  simp only [sum_sub_distrib,h.last,h.init,mul_one] at u ⊢
  linarith

end Transfer
end
end

/-! Slope -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Real
theorem link_slope (x J : ℝ) (h : 0 ≤ tanh J) :
    (tanh (x+J)-tanh (x-J))/2 = sinh (2*J)/(cosh (2*x)+cosh (2*J)) ∧
    (tanh (x+J)-tanh (x-J))/2 ∈ Set.Icc 0 (tanh J) := by
  have d : cosh (2*x)+cosh (2*J) = 2*cosh (x+J)*cosh (x-J) := by
    rw [cosh_add,cosh_sub,cosh_two_mul,cosh_two_mul]
    linear_combination (-2 * cosh J ^ 2 + 1) * cosh_sq_sub_sinh_sq x +
      (-2 * sinh x ^ 2 - 1) * cosh_sq_sub_sinh_sq J
  have a := cosh_pos (x+J)
  have b := cosh_pos (x-J)
  have eq : (tanh (x+J)-tanh (x-J))/2 =
      sinh (2*J)/(cosh (2*x)+cosh (2*J)) := by
    rw [d,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh]
    field_simp
    rw [sinh_add,sinh_sub,cosh_add,cosh_sub,mul_comm J 2,sinh_two_mul]
    linear_combination 2*sinh J*cosh J * cosh_sq_sub_sinh_sq x
  refine ⟨eq,?_⟩
  rw [eq]
  have l : 0 < cosh (2*x)+cosh (2*J) := add_pos (cosh_pos _) (cosh_pos _)
  have t : sinh (2*J) = tanh J * (1+cosh (2*J)) := by
    rw [sinh_two_mul,tanh_eq_sinh_div_cosh,cosh_two_mul]
    have := cosh_pos J
    field_simp
    linear_combination sinh J * cosh_sq_sub_sinh_sq J
  rw [t]
  have := cosh_pos (2*J)
  refine ⟨by positivity,(div_le_iff₀ l).mpr (mul_le_mul_of_nonneg_left ?_ h)⟩
  rw [cosh_two_mul x,cosh_sq]
  nlinarith [sq_nonneg (sinh x)]

end Transfer
end
end

/-! Representation -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

/-- The representing measure is normalized at zero. A pole w contributes
    w²/(w²+s²) and has time density w exp(-w |t|)/2. -/
def properLine (σ : Measure ℝ) (t : ℝ) := ∫ w, (w/2)*free w t ∂σ
def proper (σ : Measure ℝ) := dm (properLine σ)
def stieltjes (σ : Measure ℝ) (s : ℝ) := ∫ w, w^2/(w^2+s^2) ∂σ
variable {σ : Measure ℝ} [IsFiniteMeasure σ]
theorem proper_meas : Measurable (properLine σ) := by
  exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    (f := fun t w : ℝ => w/2*free w t)
    (Measurable.stronglyMeasurable (by unfold Function.uncurry free; fun_prop)))

omit [IsFiniteMeasure σ] in
theorem proper_nn (a : ∀ᵐ w ∂σ, 0 < w) (t : ℝ) : 0 ≤ properLine σ t := by
  apply integral_nonneg_of_ae
  filter_upwards [a] with w hw
  unfold free
  positivity

theorem proper_data (a : ∀ᵐ w ∂σ, 0 < w) :
    IsFiniteMeasure (proper σ) ∧
    (∀ s, (∫ t, Real.sin (s*t) ∂proper σ) = 0) ∧
    ∀ s, mc (proper σ) s = stieltjes σ s := by
  have h : Integrable (Function.uncurry (fun w t : ℝ => w/2*free w t))
      (σ.prod volume) := by
    apply (integrable_prod_iff (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry free; fun_prop))).mpr
    constructor
    · filter_upwards [a] with w hw
      exact (free_integral _ hw).1.const_mul (w/2)
    · apply (integrable_const (1:ℝ)).congr
      filter_upwards [a] with w hw
      change 1 = ∫ t, ‖w/2*free w t‖
      have l (t : ℝ) : 0 ≤ w/2*free w t := by unfold free; positivity
      simp_rw [Real.norm_of_nonneg (l _),integral_const_mul,(free_integral w hw).2]
      field_simp
  have hi : Integrable (properLine σ) := h.integral_prod_right
  refine ⟨dm_finite hi (proper_nn a),fun s => ?_,fun s => ?_⟩
  · have e (t : ℝ) : properLine σ (-t) = properLine σ t := by simp [properLine,free]
    have r := integral_neg_eq_self (fun t : ℝ => Real.sin (s*t)*properLine σ t) volume
    simp only [mul_neg,Real.sin_neg,e,neg_mul,integral_neg] at r
    rw [proper,dm_int proper_meas (proper_nn a)]
    linarith
  · have j : Integrable (Function.uncurry
        (fun w t : ℝ => Real.cos (s*t)*(w/2*free w t))) (σ.prod volume) :=
      h.bdd_mul (f := fun p : ℝ × ℝ => Real.cos (s*p.2)) (by fun_prop)
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [mc,proper,dm_int proper_meas (proper_nn a)]
    unfold properLine stieltjes
    simp_rw [← integral_const_mul]
    refine (integral_integral_swap j).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [a] with w hw
    simp_rw [mul_left_comm (Real.cos _) (w/2),integral_const_mul,free_cos hw]
    ring

end Transfer
end
end

/-! Uniqueness -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {Q R : Measure ℝ} [IsFiniteMeasure Q] [IsFiniteMeasure R]
theorem char_int (s : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (↑s * ↑t * Complex.I)) Q :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun t => by
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I])

theorem char_add (s : ℝ) : charFun (Q+R) s = charFun Q s + charFun R s := by
  simp only [charFun_apply_real,integral_add_measure (char_int s) (char_int s)]

theorem char_even (s : ℝ) (h : (∫ t, Real.sin (s*t) ∂Q) = 0) :
    charFun Q s = (mc Q s : ℂ) := by
  rw [charFun_apply_real]
  apply Complex.ext
  · change RCLike.re (_ : ℂ) = _
    rw [← integral_re (char_int s)]
    simp [RCLike.re,Complex.exp_re,mc]
  · change RCLike.im (_ : ℂ) = _
    rw [← integral_im (char_int s)]
    simpa [RCLike.im,Complex.exp_im] using h

variable {G K : ℝ → ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ]
theorem renew_from_removal (hg : Spectral G) (hk : Spectral K)
    (gm : Measurable G) (gi : Integrable G) (gn : ∀ t, 0 ≤ G t)
    (km : Measurable K) (ki : Integrable K) (kn : ∀ t, 0 ≤ K t)
    (pos : ∀ᵐ w ∂σ, 0 < w)
    (remove : ∀ s, stieltjes σ s = mc (dm G) s / (1+mc (dm K) s*mc (dm G) s)) :
    dm G = proper σ + proper σ ∗ (dm K ∗ dm G) := by
  obtain ⟨fin,sin,cos⟩ := proper_data pos
  have := dm_finite ki kn
  have := dm_finite gi gn
  have : IsFiniteMeasure (dm K ∗ dm G) := by unfold Measure.conv; infer_instance
  have : IsFiniteMeasure (proper σ ∗ (dm K ∗ dm G)) := by unfold Measure.conv; infer_instance
  apply Measure.ext_of_charFun
  funext s
  have k0 : 0 ≤ mc (dm K) s := (axis_sign hk ki s).elim (fun e => e.1.ge) le_of_lt
  have g0 : 0 ≤ mc (dm G) s := (axis_sign hg gi s).elim (fun e => e.1.ge) le_of_lt
  rw [char_add,charFun_conv,charFun_conv,char_even _ (sin s),
    char_even _ (spectral_sine hk km kn s),char_even _ (spectral_sine hg gm gn s),
    cos,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  rw [remove]
  field_simp

end Transfer
end
end

/-! Comparison -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

def series (E K : Measure ℝ) : ℕ → Measure ℝ :=
  Nat.rec (motive := fun _ => Measure ℝ) E (fun _ A => A ∗ (K ∗ E))

theorem series_zero (E K : Measure ℝ) : series E K 0 = E := rfl
theorem series_next (E K : Measure ℝ) (j : ℕ) :
    series E K (j+1) = series E K j ∗ (K ∗ E) := rfl

def Comparison (Γ : ℝ) (K f : ℝ → ℝ) :=
  dm f ≤ Measure.sum (series (dm (free (2*Γ))) (dm K))

theorem dm_total {f : ℝ → ℝ} (i : Integrable f) (p : ∀ t, 0 ≤ f t) :
    dm f univ = ENNReal.ofReal (∫ t, f t) := by
  rw [dm,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ p)]

theorem conv_total (A B : Measure ℝ) [SFinite B] : (A ∗ B) univ = A univ * B univ := by
  rw [Measure.conv,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  simpa using Measure.prod_prod (μ := A) (ν := B) univ univ

end Transfer
end
end

/-! Series -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer
theorem series_estimate {Γ : ℝ} {K f : ℝ → ℝ} (ha : 0 < Γ) (ki : Integrable K)
    (kn : ∀ t, 0 ≤ K t) (kg : (∫ t, K t) < Γ) (fm : Measurable f)
    (fn : ∀ t, 0 ≤ f t) (h : Comparison Γ K f) :
    Integrable f ∧ (∫ t, f t) ≤ (Γ-(∫ t, K t))⁻¹ := by
  let k := ∫ t, K t
  let E := dm (free (2*Γ))
  have kp : 0 ≤ k := integral_nonneg kn
  have p : 0 ≤ k/Γ := by positivity
  have l : k/Γ < 1 := (div_lt_one ha).mpr kg
  have a := free_integral (2*Γ) (by positivity)
  have n (t : ℝ) : 0 ≤ free (2*Γ) t := (Real.exp_pos _).le
  have := dm_finite ki kn
  have : IsFiniteMeasure E := dm_finite a.1 n
  have : IsFiniteMeasure (dm K ∗ E) := by unfold Measure.conv; infer_instance
  have u : E univ = ENNReal.ofReal (1/Γ) := by
    unfold E
    rw [dm_total a.1 n,a.2,show 2/(2*Γ) = 1/Γ by field_simp]
  have e (j : ℕ) : series E (dm K) j univ = ENNReal.ofReal (1/Γ*(k/Γ)^j) := by
    induction j with
    | zero => simpa [series_zero] using u
    | succ j ih =>
      rw [series_next,conv_total,conv_total,ih,u,dm_total ki kn,← ENNReal.ofReal_mul kp,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold k
      rw [pow_succ]
      ring
  have r : dm f univ ≤ Measure.sum (series E (dm K)) univ := h univ
  have sm := (hasSum_geometric_of_lt_one p l).mul_left (1/Γ)
  rw [Measure.sum_apply _ MeasurableSet.univ] at r
  simp_rw [e] at r
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sm.summable,sm.tsum_eq] at r
  have fi : Integrable f := by
    have e := r.trans_lt ENNReal.ofReal_lt_top
    rw [dm,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at e
    exact (lintegral_ofReal_ne_top_iff_integrable fm.aestronglyMeasurable
      (ae_of_all _ fn)).mp e.ne
  refine ⟨fi,?_⟩
  rw [dm_total fi fn] at r
  have d := (ENNReal.ofReal_le_ofReal_iff (by have := sub_pos.mpr l; positivity)).mp r
  apply d.trans_eq
  change 1/Γ*(1-k/Γ)⁻¹ = (Γ-k)⁻¹
  rw [show 1-k/Γ = (Γ-k)/Γ by field_simp]
  have nk : Γ-k ≠ 0 := (sub_pos.mpr kg).ne'
  field_simp

end Transfer
end
end

/-! Boundary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]

/-- The normalized full-bath Stieltjes input, including zero response. -/
def Removal {ι : Type} (G : ι → ℝ → ℝ) (K : ℝ → ℝ) (σ : ι → Measure ℝ) :=
  ∀ i, (∀ᵐ w ∂σ i, 0 < w) ∧ ∀ s,
    stieltjes (σ i) s = mc (dm (G i)) s / (1+mc (dm K) s*mc (dm (G i)) s)

def susc {ι : Type} (G : ι → ℝ → ℝ) (i : ι) := ∫ t, G i t

theorem spectral_basic {f : ℝ → ℝ} (a : Spectral f) : Measurable f ∧ ∀ t, 0 ≤ f t := by
  obtain ⟨τ,hτ,h,rfl⟩ := a
  refine ⟨?_,line_nn τ⟩
  by_cases z : τ = 0
  · subst τ; unfold line; simp
  exact (continuous_line (show Inelastic τ from ⟨h,z⟩)).measurable

omit [IsProbabilityMeasure ν] [IsFiniteMeasure μ] in
theorem construct_stationary
    (joint : Measurable (Function.uncurry G)) (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (freeBound : ∀ i, Comparison Γ K (G i)) (rem : Removal G K σ) :
    Stationary μ ν (susc G) K G (fun i => proper (σ i)) ∧
    ∀ i, susc G i ≤ (Γ-(∫ t, K t))⁻¹ := by
  obtain ⟨km,kn⟩ := spectral_basic sk
  have a (i : H) := spectral_basic (gi i)
  have b (i : H) := series_estimate ha ki kn kg (a i).1 (a i).2 (freeBound i)
  exact ⟨⟨fun i => (a i).2, joint, fun i => (b i).1, mean, fun _ => rfl,
    fun i => (proper_data (rem i).1).1, fun i => renew_from_removal (gi i) sk
      (a i).1 (b i).1 (a i).2 km ki kn (rem i).1 (rem i).2⟩,fun i => (b i).2⟩

end Transfer
end
end

/-! Result -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]

/-- Conditional on the stated comparison inputs. The renewal, both weighted estimates,
    real scalar equation and second-moment bootstrap are internal. -/
theorem conditional_branches
    {F : ℂ → H → ℂ} {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (joint : Measurable (Function.uncurry G)) (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (freeBound : ∀ i, Comparison Γ K (G i)) (rem : Removal G K σ)
    (complexAxis : 0 < α → Channel μ α ν F) (row : Diagram Γ K (fun i => proper (σ i))) :
    loading ν (susc G) α ≤ 1 ∧ μ {0} = 0 ∧
    (loading ν (susc G) α < 1 → Gap μ ∧ ExpMoment μ) ∧
    (0 < α →
      (∀ z : ℂ, 0 < z.im → (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖response μ z‖ ≤ 1/Real.sqrt α) ∧
      μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
      μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
      (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α))) ∧
      ∀ w : ℝ, μ {w} = 0) ∧
    (loading ν (susc G) α = 1 →
      let B := coefficient ν (susc G) (fun i => slope (proper (σ i))) (half (dm N)) α
      0 < B ∧
      Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi))) := by
  obtain ⟨g,bd⟩ := construct_stationary joint mean gi sk ki ha kg freeBound rem
  exact from_line_and_diagram I c j hc hj hn hk hα a g gi sk ha kg bd complexAxis row

end Transfer
end
end

/-! Smoothing -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : ℝ}

def wave (Q : Measure ℝ) (x s : ℝ) :=
  (Complex.exp ((↑(-s*x) : ℂ)*Complex.I)*charFun Q s).re
def bump (a x : ℝ) := 2*a/(a^2+x^2)
def convTest (Q : Measure ℝ) (a x : ℝ) := ∫ t, bump a (t-x) ∂Q

theorem wave_eq (x s : ℝ) :
    wave Q x s = ∫ t, Real.cos ((t-x)*s) ∂Q := by
  rw [wave,charFun_apply_real,← integral_const_mul]
  change RCLike.re (_ : ℂ) = _
  rw [← integral_re ((char_int s).const_mul _)]
  apply integral_congr_ae
  filter_upwards with t
  change Complex.re _ = _
  rw [← Complex.exp_add,show ((↑(-s*x) : ℂ)*Complex.I)+↑s*↑t*Complex.I =
    ↑((t-x)*s)*Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

omit [IsFiniteMeasure Q] in
theorem wave_bound (x s : ℝ) : |wave Q x s| ≤ Q.real univ := by
  unfold wave
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact norm_charFun_le _

theorem wave_int (ha : 0 < a) (x : ℝ) : Integrable (fun s => wave Q x s*free a s) :=
  (free_integral a ha).1.bdd_mul (f := wave Q x)
    (Measurable.aestronglyMeasurable (by unfold wave; fun_prop))
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact wave_bound x s)

theorem wave_invert (ha : 0 < a) (x : ℝ) :
    (∫ s, wave Q x s*free a s) = convTest Q a x := by
  have i : Integrable (fun z : ℝ × ℝ => free a z.2) (Q.prod volume) :=
    (free_integral _ ha).1.comp_snd _
  have w : Integrable (Function.uncurry (fun t s : ℝ => Real.cos ((t-x)*s)*free a s))
      (Q.prod volume) := i.bdd_mul (f := fun p : ℝ × ℝ => Real.cos ((p.1-x)*p.2))
        (by fun_prop) (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simp_rw [wave_eq,← integral_mul_const (free _ _) (fun t => Real.cos ((t-x)*_))]
  refine (integral_integral_swap w).symm.trans ?_
  simp_rw [free_cos ha]
  rfl

end Transfer
end
end

/-! Order -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : ℝ}

theorem smooth_order {T : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (T n)]
    (h : ∀ s, Tendsto (fun n => charFun (T n) s) atTop (𝓝 (charFun Q s-charFun P s)))
    (ha : 0 < a) (x : ℝ) : convTest P a x ≤ convTest Q a x := by
  have b := (h 0).norm.eventually (gt_mem_nhds
    (lt_add_one ‖charFun Q 0-charFun P 0‖))
  let C := ‖charFun Q 0-charFun P 0‖+1
  have l : Tendsto (fun n => ∫ s, wave (T n) x s * free a s) atTop
      (𝓝 (∫ s, (wave Q x s-wave P x s)*free a s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => C*free a s) (Eventually.of_forall fun n => (wave_int ha x).1)
      ?_ ((free_integral a ha).1.const_mul _) ?_
    · filter_upwards [b] with n hn
      have lt : (T n).real univ ≤ C := by
        change ‖charFun (T n) 0‖ < C at hn
        simpa [charFun_zero,abs_of_nonneg measureReal_nonneg] using hn.le
      filter_upwards with s
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (show 0 ≤ free a s from (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right ((wave_bound _ _).trans lt) (Real.exp_pos _).le
    · filter_upwards with s
      have j := (Complex.continuous_re.tendsto _).comp
        ((h s).const_mul (Complex.exp (↑(-s*x)*Complex.I)))
      simpa only [Function.comp_def,mul_sub,Complex.sub_re,wave] using j.mul_const (free a s)
  have nn : 0 ≤ ∫ s, (wave Q x s-wave P x s)*free a s := by
    apply ge_of_tendsto l
    filter_upwards with n
    rw [wave_invert ha]
    exact integral_nonneg fun t => by unfold bump; positivity
  simp_rw [sub_mul] at nn
  rw [integral_sub (wave_int ha x) (wave_int ha x),wave_invert ha,wave_invert ha] at nn
  exact sub_nonneg.mp nn

end Transfer
end
end

/-! Approximate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : ℝ}

theorem bump_one : Integrable (bump 1) ∧ 0 < ∫ x, bump 1 x := by
  have i : Integrable (bump 1) := by
    unfold bump; simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul 2
  exact ⟨i,integral_pos_of_integrable_nonneg_nonzero (x := 0)
    (by unfold bump; exact continuous_const.div (by fun_prop) (fun x => by positivity)) i
    (fun _ => by unfold bump; positivity) (by norm_num [bump])⟩

theorem bump_scale (ha : 0 < a) (y : ℝ) : bump a (a*y) = a⁻¹ * bump 1 y := by
  unfold bump
  have hp : 0 < a^2+(a*y)^2 := by positivity
  field_simp

theorem bump_int (ha : 0 < a) : Integrable (bump a) := by
  rw [← integrable_comp_mul_left_iff _ ha.ne']
  simp_rw [bump_scale ha]
  exact bump_one.1.const_mul _

variable {f : ℝ → ℝ}
theorem test_eq (ha : 0 < a) (x : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t*bump a (x-t)) = ∫ y, f (x+a*y)*bump 1 y := by
  let g (z : ℝ) := f (x+z)*bump a z
  have e : (∫ t, f t*bump a (x-t)) = ∫ z, g z := by
    rw [← integral_add_left_eq_self (fun t => f t*bump a (x-t)) x]
    simp [g,bump]
  have q := Measure.integral_comp_mul_left g a
  unfold g at q
  simp_rw [bump_scale ha,mul_left_comm (f _) a⁻¹] at q
  rw [integral_const_mul,abs_of_pos (inv_pos.mpr ha),smul_eq_mul] at q
  exact e.trans ((mul_left_cancel₀ (inv_ne_zero ha.ne') q).symm)

theorem test_smooth (Q : Measure ℝ) [IsFiniteMeasure Q] (ha : 0 < a)
    (c : Continuous f) (b : ∀ x, |f x| ≤ 1) :
    Integrable (fun x => f x * convTest Q a x) ∧
    (∫ x, f x * convTest Q a x) =
      ∫ z : ℝ × ℝ, f (z.1+a*z.2)*bump 1 z.2 ∂Q.prod volume := by
  have i : Integrable (Function.uncurry (fun t x => bump a (t-x))) (Q.prod volume) := by
    apply (integrable_prod_iff (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry bump; fun_prop))).mpr
    refine ⟨ae_of_all _ fun t => ?_,(integrable_const (∫ x, ‖bump a x‖)).congr ?_⟩
    · have e (y : ℝ) : bump a (y-t) = bump a (t-y) := by unfold bump; rw [sub_sq_comm]
      simpa only [Function.uncurry_apply_pair,e] using (bump_int ha).comp_sub_right t
    · filter_upwards with t
      have r := integral_add_left_eq_self (fun x => ‖bump a (t-x)‖) t (μ := volume)
      simpa [bump, Function.uncurry] using r
  have j : Integrable (Function.uncurry (fun t x => f x*bump a (t-x))) (Q.prod volume) :=
    i.bdd_mul (f := fun z : ℝ × ℝ => f z.2) (by fun_prop)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact b _)
  have j' : Integrable (fun z : ℝ × ℝ => f (z.1+a*z.2)*bump 1 z.2) (Q.prod volume) :=
    (bump_one.1.comp_snd Q).bdd_mul (f := fun z : ℝ × ℝ => f (z.1+a*z.2)) (by fun_prop)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact b _)
  unfold convTest
  simp_rw [← integral_const_mul]
  refine ⟨j.integral_prod_right,?_⟩
  rw [← integral_integral_swap j,integral_prod _ j']
  simp_rw [test_eq ha]

end Transfer
end
end

/-! FourierOrder -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : ℝ}

theorem approximation (Q : Measure ℝ) [IsFiniteMeasure Q] {f : ℝ → ℝ}
    (c : Continuous f) (b : ∀ x, |f x| ≤ 1) :
    Tendsto (fun a => ∫ x, f x * convTest Q a x) (𝓝[>] 0)
      (𝓝 ((∫ x, f x ∂Q)*(∫ y, bump 1 y))) := by
  have j : Tendsto
      (fun a : ℝ => ∫ z : ℝ × ℝ, f (z.1+a*z.2)*bump 1 z.2 ∂Q.prod volume)
      (𝓝[>] 0) (𝓝 (∫ z : ℝ × ℝ, f z.1*bump 1 z.2 ∂Q.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => bump 1 z.2)
      ?_ ?_ (bump_one.1.comp_snd Q) ?_
    · exact Eventually.of_forall fun a => Measurable.aestronglyMeasurable (by unfold bump; fun_prop)
    · filter_upwards with a
      filter_upwards with z
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by unfold bump; positivity : 0 ≤ bump 1 z.2)]
      exact mul_le_of_le_one_left (by unfold bump; positivity) (b _)
    · filter_upwards with z
      have u : Continuous (fun a : ℝ => f (z.1+a*z.2)*bump 1 z.2) := by fun_prop
      simpa using u.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  rw [integral_prod_mul f (bump 1)] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (test_smooth Q ha c b).2.symm

theorem fourier_order {T : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (T n)]
    (h : ∀ s, Tendsto (fun n => charFun (T n) s) atTop (𝓝 (charFun Q s-charFun P s))) :
    P ≤ Q := by
  have l (f : ℝ → ℝ) (hf : Continuous f) (r : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
      (∫ t, f t ∂P) ≤ ∫ t, f t ∂Q := by
    have b (x : ℝ) : |f x| ≤ 1 := by rw [abs_of_nonneg (r x).1]; exact (r x).2
    apply le_of_mul_le_mul_right _ bump_one.2
    apply le_of_tendsto_of_tendsto (approximation P hf b) (approximation Q hf b)
    filter_upwards [self_mem_nhdsWithin] with a ha
    apply integral_mono (test_smooth P ha hf b).1 (test_smooth Q ha hf b).1
    exact fun x => mul_le_mul_of_nonneg_left (smooth_order h ha x) (r x).1
  apply Measure.le_iff.mpr
  intro S hs
  rw [hs.measure_eq_iSup_isCompact P]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun c => le_trans ?_ (measure_mono hK)
  apply (ENNReal.toReal_le_toReal (measure_ne_top P K) (measure_ne_top Q K)).mp
  apply le_of_tendsto_of_tendsto
    (tendsto_integral_thickenedIndicator_of_isClosed P c.isClosed
      (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat)
    (tendsto_integral_thickenedIndicator_of_isClosed Q c.isClosed
      (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat)
  filter_upwards with n
  apply l
  · exact NNReal.continuous_coe.comp (BoundedContinuousFunction.continuous _)
  · exact fun t => ⟨by positivity,by
      exact_mod_cast thickenedIndicator_le_one (Nat.one_div_pos_of_nat (n := n)) K t⟩

end Transfer
end
end

/-! Rows -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {ι : Type} [Fintype ι] {s : ℝ}

def phase (s x : ℝ) := Complex.exp (↑(s*x)*Complex.I)
def row (x : ι → ℝ) (M : Matrix ι ι ℝ) (i : ι) (s : ℝ) :=
  ∑ j, (M i j : ℂ)*phase s (x j-x i)

theorem phase_norm (s t : ℝ) : ‖phase s t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem row_product (x : ι → ℝ) (M N : Matrix ι ι ℝ) (i : ι) (s : ℝ) :
    row x (M*N) i s = ∑ j, (M i j : ℂ)*phase s (x j-x i)*row x N j s := by
  unfold row
  simp_rw [Matrix.mul_apply,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  have e : phase s (x k-x i) = phase s (x j-x i)*phase s (x k-x j) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e,Complex.ofReal_mul]
  ring

theorem row_error (x : ι → ℝ) (G P D : Matrix ι ι ℝ) (i : ι) (s : ℝ) (z : ℂ)
    (h : G = P+P*D) :
    ‖row x G i s - row x P i s*(1+z)‖ ≤ ∑ j, |P i j| * ‖row x D j s-z‖ := by
  have e : row x G i s - row x P i s*(1+z) =
      ∑ j, (P i j : ℂ)*phase s (x j-x i)*(row x D j s-z) := by
    have t : row x G i s = row x P i s + row x (P*D) i s := by
      simp [h,row,add_mul,Finset.sum_add_distrib]
    rw [t,row_product,mul_add,mul_one,add_sub_add_left_eq_sub]
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    rw [row,Finset.sum_mul]
  rw [e]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun _ _ => by simp [phase_norm]

end Transfer
end
end

/-! Jordan -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {ι : Type} [Fintype ι] {s : ℝ}

def atoms (x w : ι → ℝ) : Measure ℝ := ∑ j, ENNReal.ofReal (w j) • Measure.dirac (x j)
theorem atoms_finite (x w : ι → ℝ) : IsFiniteMeasure (atoms x w) := by
  constructor
  rw [atoms,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

theorem char_atoms (x w : ι → ℝ) (s : ℝ) :
    charFun (atoms x w) s = ∑ j, (↑(max (w j) 0):ℂ)*phase s (x j) := by
  rw [charFun_apply_real,atoms,integral_finsetSum_measure]
  · apply sum_congr rfl
    intro j _
    rw [integral_smul_measure,integral_dirac,Complex.real_smul,phase,Complex.ofReal_mul]
    congr 2
  · intro i _
    have : IsFiniteMeasure (ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
      constructor
      rw [Measure.smul_apply]
      simp
    exact char_int s

def posRow (x : ι → ℝ) (P : Matrix ι ι ℝ) (i : ι) :=
  atoms (fun j => x j-x i) (fun j => P i j)

theorem signed_row (x : ι → ℝ) (P : Matrix ι ι ℝ) (i : ι) (s : ℝ) :
    charFun (posRow x P i) s - charFun (posRow x (-P) i) s = row x P i s := by
  rw [posRow,posRow,char_atoms,char_atoms,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sub_mul,← Complex.ofReal_sub,Matrix.neg_apply]
  have t : max (P i j) 0 - max (-P i j) 0 = P i j := by
    rcases le_total (P i j) 0 with a|a
    · rw [max_eq_right a,max_eq_left (by linarith)];ring
    · rw [max_eq_left a,max_eq_right (by linarith)];ring
  rw [t]

end Transfer
end
end

/-! Interior -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {d : ℕ → ℕ} {x : ∀ n, Fin (d n) → ℝ}
  {A D : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {B s : ℝ} {z : ℂ}

def Interior (x : ∀ n, Fin (d n) → ℝ)
    (A : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ) (s : ℝ) (z : ℂ) :=
  ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |x n i| ≤ L → ‖row (x n) (A n) i s-z‖ ≤ ε

def Tails (x : ∀ n, Fin (d n) → ℝ)
    (A : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ) :=
  ∀ L ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, ∀ i, |x n i| ≤ L →
    (∑ j, if R < |x n j| then |A n i j| else 0) ≤ ε

def RowBound (A : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ) (B : ℝ) :=
  ∀ n i, (∑ j, |A n i j|) ≤ B

theorem row_norm (b : RowBound A B) (n : ℕ) (i : Fin (d n)) (s : ℝ) :
    ‖row (x n) (A n) i s‖ ≤ B := by
  apply (norm_sum_le _ _).trans
  simpa [phase_norm] using b n i

theorem row_transport (h : Interior x D s z) (t : Tails x A)
    (b : RowBound A B) (c : RowBound D B) (bp : 0 < B)
    (L ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, |x n i| ≤ L →
      (∑ j, |A n i j| * ‖row (x n) (D n) j s-z‖) ≤ ε := by
  let W := B+‖z‖
  have wp : 0 < W := by unfold W; positivity
  obtain ⟨R,r⟩ := t L (ε/2/W) (by positivity)
  filter_upwards [r,h R (ε/2/B) (by positivity)] with n a l
  intro i hi
  calc
    _ ≤ ∑ j, (|A n i j| *(ε/2/B) + (if R < |x n j| then |A n i j| else 0)*W) := by
      apply sum_le_sum
      intro j _
      split
      · apply le_add_of_nonneg_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add_left (row_norm c n j s) _)) (abs_nonneg _)
      · next h' =>
        rw [zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_left (l j (le_of_not_gt h')) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      apply (add_le_add (mul_le_mul_of_nonneg_right (b n i) (by positivity : 0 ≤ ε/2/B))
        (mul_le_mul_of_nonneg_right (a i hi) wp.le)).trans
      rw [div_mul_cancel₀ _ wp.ne',mul_div_cancel₀ _ bp.ne']
      linarith

end Transfer
end
end

/-! Product -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {d : ℕ → ℕ} {x : ∀ n, Fin (d n) → ℝ}
  {A D : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {B s : ℝ} {z : ℂ}

theorem interior_product {w : ℂ} (h : Interior x D s z) (g : Interior x A s w) (t : Tails x A)
    (b : RowBound A B) (c : RowBound D B) (bp : 0 < B) :
    Interior x (fun n => A n * D n) s (w*z) := by
  intro L ε he
  have up : 0 < 1+‖z‖ := by positivity
  filter_upwards [row_transport h t b c bp L (ε/2) (by positivity),
    g L (ε/2/(1+‖z‖)) (by positivity)] with n p q
  intro i hi
  have e : row (x n) (A n * D n) i s - row (x n) (A n) i s*z =
      ∑ j, (A n i j:ℂ)*phase s (x n j-x n i)*(row (x n) (D n) j s-z) := by
    rw [row_product]
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    rw [row,Finset.sum_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (row (x n) (A n) i s*z) _).trans
  rw [e,← sub_mul,norm_mul]
  apply (add_le_add _ _).trans (le_of_eq (add_halves ε))
  · apply (norm_sum_le _ _).trans
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,phase_norm,mul_one] using p i hi
  · exact (mul_le_mul (q i hi) (by linarith : ‖z‖ ≤ 1+‖z‖)
      (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ up.ne')

theorem product_bound (b : RowBound A B) (c : RowBound D B) (bp : 0 < B) :
    RowBound (fun n => A n * D n) (B*B) := by
  intro n i
  simp only [Matrix.mul_apply]
  refine (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (b n i) bp.le)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  simp_rw [abs_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (c n j) (abs_nonneg _)

end Transfer
end
end

/-! Convergence -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {d : ℕ → ℕ} {x : ∀ n, Fin (d n) → ℝ}
  {A D : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {B s : ℝ} {z : ℂ}

variable {Y : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {o : ∀ n, Fin (d n)}
theorem residual_limit {w : ℂ}
    (h : Interior x D s z) (g : Interior x Y s w) (t : Tails x A)
    (b : RowBound A B) (c : RowBound D B) (bp : 0 < B)
    (renew : ∀ n, Y n = A n + A n * D n)
    (root : ∀ n, x n (o n) = 0) (nz : 1+z ≠ 0) :
    Tendsto (fun n => row (x n) (A n) (o n) s) atTop (𝓝 (w/(1+z))) := by
  have y : Tendsto (fun n => row (x n) (Y n) (o n) s) atTop (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [g 0 (ε/2) (by positivity)] with n u
    rw [dist_eq_norm]
    exact (u _ (by rw [root,abs_zero])).trans_lt (half_lt_self he)
  have e : Tendsto (fun n => row (x n) (Y n) (o n) s - row (x n) (A n) (o n) s*(1+z))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [row_transport h t b c bp 0 (ε/2) (by positivity)] with n u
    rw [dist_zero_right]
    exact ((row_error _ _ _ _ _ _ _ (renew n)).trans
      (u _ (by rw [root,abs_zero]))).trans_lt (half_lt_self he)
  simpa only [sub_sub_cancel,sub_zero,mul_div_cancel_right₀ _ nz] using (y.sub e).div_const (1+z)

theorem signed_limit {w v : ℂ}
    (h : Interior x D s z) (g : Interior x Y s w) (u : Interior x A s v)
    (td : Tails x D)
    (b : RowBound A B) (c : RowBound D B) (bp : 1 ≤ B)
    {J : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    (tj : Tails x J) (j : RowBound J B)
    (renew : ∀ n, Y n = J n + J n * (D n * A n))
    (root : ∀ n, x n (o n) = 0) (nz : 1+z*v ≠ 0) :
    Tendsto (fun n => row (x n) (J n) (o n) s) atTop (𝓝 (w/(1+z*v))) := by
  have p : 0 < B := zero_lt_one.trans_le bp
  exact residual_limit (interior_product u h td c b p) g tj
    (fun n i => (j n i).trans (le_mul_of_one_le_right p.le bp))
    (product_bound c b p) (by positivity) renew root nz

end Transfer
end
end

/-! Passage -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {d : ℕ → ℕ} {x : ∀ n, Fin (d n) → ℝ}
  {A D : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {B s : ℝ} {z : ℂ}

variable {o : ∀ n, Fin (d n)} {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem signed_order (U : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (U n)]
    (dom : ∀ n, posRow (x n) (A n) (o n) ≤ U n)
    (pos : ∀ t, Tendsto (fun n => charFun (U n) t) atTop (𝓝 (charFun Q t)))
    (sg : ∀ t, Tendsto (fun n => row (x n) (A n) (o n) t) atTop (𝓝 (charFun P t))) :
    P ≤ Q := by
  let L := fun n => posRow (x n) (A n) (o n)
  let R := fun n => posRow (x n) (-(A n)) (o n)
  have lf (n : ℕ) : IsFiniteMeasure (L n) := atoms_finite _ _
  have rf (n : ℕ) : IsFiniteMeasure (R n) := atoms_finite _ _
  have df (n : ℕ) : IsFiniteMeasure (U n-L n) := isFiniteMeasure_of_le _ Measure.sub_le
  let T := fun n => (U n-L n)+R n
  have tf (n : ℕ) : IsFiniteMeasure (T n) := by unfold T; infer_instance
  apply fourier_order (T := T)
  intro s
  apply ((pos s).sub (sg s)).congr
  intro n
  have e : charFun (U n-L n) s + charFun (L n) s = charFun (U n) s := by
    rw [← char_add,Measure.sub_add_cancel_of_le (dom n)]
  unfold T
  rw [char_add,← signed_row,← e]
  change _ - (charFun (L n) s-charFun (R n) s) = _
  ring

end Transfer
end
end

/-! Mesh -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

/-- Normalized finite matrices. Rows carry their physical cell mass.
    The root coordinate is translated to zero before comparing laws. -/
structure Mesh (Γ : ℝ) (K G : ℝ → ℝ) where
  size : ℕ → ℕ
  x : ∀ n, Fin (size n) → ℝ
  o : ∀ n, Fin (size n)
  Y : ∀ n, Matrix (Fin (size n)) (Fin (size n)) ℝ
  D : ∀ n, Matrix (Fin (size n)) (Fin (size n)) ℝ
  J : ∀ n, Matrix (Fin (size n)) (Fin (size n)) ℝ
  B : ℝ
  lower : 1 ≤ B
  root : ∀ n, x n (o n) = 0
  spin : ∀ s, Interior x Y s (mc (dm G) s)
  bath : ∀ s, Interior x D s (mc (dm K) s)
  yb : RowBound Y B
  db : RowBound D B
  jb : RowBound J B
  dt : Tails x D
  jt : Tails x J
  finite_eq : ∀ n, Y n = J n + J n * (D n * Y n)
  upper : ℕ → Measure ℝ
  uf : ∀ n, IsFiniteMeasure (upper n)
  dom : ∀ n, posRow (x n) (J n) (o n) ≤ upper n
  marked : ℕ → Measure Record
  path : ∀ n, (marked n).map (fun z => z.2.2) ≤ paths Γ K n
  loc : ∀ n, ∀ᵐ z ∂marked n, localize n z
  finite : IsFiniteMeasure (Measure.sum (fun n => charge Γ K n (marked n)))
  bound_limit : ∀ s, Tendsto (fun n => charFun (upper n) s) atTop
    (𝓝 (charFun (Measure.sum (fun n => charge Γ K n (marked n))) s))

variable {Γ : ℝ} {K G : ℝ → ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ]

theorem finite_to_line (m : Mesh Γ K G) (hg : Spectral G) (hk : Spectral K)
    (gi : Integrable G) (ki : Integrable K) (pos : ∀ᵐ w ∂σ, 0 < w)
    (rem : ∀ s, stieltjes σ s = mc (dm G) s / (1+mc (dm K) s*mc (dm G) s)) :
    proper σ ≤ Measure.sum (fun n => charge Γ K n (m.marked n)) := by
  obtain ⟨fin,sin,cos⟩ := proper_data pos
  have := m.finite
  have := m.uf
  apply signed_order m.upper m.dom m.bound_limit
  intro s
  have k0 : 0 ≤ mc (dm K) s := (axis_sign hk ki s).elim (fun e => e.1.ge) le_of_lt
  have g0 : 0 ≤ mc (dm G) s := (axis_sign hg gi s).elim (fun e => e.1.ge) le_of_lt
  rw [char_even s (sin s),cos,rem]
  push_cast
  exact signed_limit (m.bath s) (m.spin s) (m.spin s) m.dt m.yb m.db m.lower
    m.jt m.jb m.finite_eq m.root (by exact_mod_cast
      (by positivity : 1+mc (dm K) s*mc (dm G) s ≠ 0))

end Transfer
end
end

/-! FromRows -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]
omit [IsFiniteMeasure μ] [IsProbabilityMeasure ν] in
theorem from_mesh (g : Stationary μ ν u K G (fun i => proper (σ i)))
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K) (rem : Removal G K σ)
    (rows : ∀ i, Nonempty (Mesh Γ K (G i))) :
    Diagram Γ K (fun i => proper (σ i)) := by
  intro i
  obtain ⟨m⟩ := rows i
  exact ⟨m.marked,m.path,m.loc,finite_to_line m (gi i) sk (g.gi i) ki (rem i).1 (rem i).2⟩

theorem from_open_rows
    {F : ℂ → H → ℂ} {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (joint : Measurable (Function.uncurry G)) (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (freeBound : ∀ i, Comparison Γ K (G i)) (rem : Removal G K σ)
    (complexAxis : 0 < α → Channel μ α ν F)
    (rows : ∀ i, Nonempty (Mesh Γ K (G i))) :
    loading ν (susc G) α ≤ 1 ∧ μ {0} = 0 ∧
    (loading ν (susc G) α < 1 → Gap μ ∧ ExpMoment μ) ∧
    (0 < α →
      (∀ z : ℂ, 0 < z.im → (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖response μ z‖ ≤ 1/Real.sqrt α) ∧
      μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
      μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
      (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α))) ∧
      ∀ w : ℝ, μ {w} = 0) ∧
    (loading ν (susc G) α = 1 →
      let B := coefficient ν (susc G) (fun i => slope (proper (σ i))) (half (dm N)) α
      0 < B ∧
      Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi))) := by
  obtain ⟨g,bd⟩ := construct_stationary joint mean gi sk ki ha kg freeBound rem
  exact from_line_and_diagram I c j hc hj hn hk hα a g gi sk ha kg bd complexAxis
    (from_mesh g gi sk ki rem rows)

end Transfer
end
end

/-! Gram -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
def pulse (w x r : ℝ) := if r ≤ x then Real.exp (w*(r-x)) else 0
theorem pulse_pair {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    Integrable (fun r => pulse w x r*pulse w y r) ∧
    (∫ r, pulse w x r*pulse w y r) = free w (x-y)/(2*w) := by
  have p : 0 < 2*w := by positivity
  have e : (fun r => pulse w x r*pulse w y r) = (Iic (min x y)).indicator
      (fun r => Real.exp (-w*(x+y))*Real.exp (2*w*r)) := by
    funext r
    simp only [pulse,indicator,Set.mem_Iic,le_min_iff]
    split_ifs <;> simp_all
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [e,integral_indicator measurableSet_Iic,integral_const_mul, integral_exp_mul_Iic p]
  refine ⟨(integrable_indicator_iff measurableSet_Iic).mpr ((integrableOn_exp_mul_Iic p _).const_mul _),?_⟩
  rw [← mul_div_assoc,← Real.exp_add,free]
  congr 2
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith : x-y ≤ 0)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (by linarith : 0 ≤ x-y)]
    ring

theorem gram_free {ι : Type} [Fintype ι] (x v : ι → ℝ) {w : ℝ} (hw : 0 < w) :
    0 ≤ ∑ i, ∑ j, v i*free w (x i-x j)*v j := by
  let f (i j : ι) (r : ℝ) := v i * (pulse w (x i) r*pulse w (x j) r) * v j
  have h (i j : ι) : Integrable (f i j) :=
    (((pulse_pair hw _ _).1.const_mul _).mul_const _)
  have l : 0 ≤ ∫ r, ∑ i, ∑ j, f i j r := by
    apply integral_nonneg
    intro r
    have e : (∑ i, ∑ j, f i j r) = (∑ i, v i * pulse w (x i) r)^2 := by
      rw [sq,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by unfold f; ring
    exact (sq_nonneg _).trans_eq e.symm
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))] at l
  have r (i : ι) : (∫ r, ∑ j, f i j r) = ∑ j, ∫ r, f i j r := integral_finsetSum _ (fun j _ => h i j)
  simp_rw [r] at l
  rw [← zero_mul (2*w),← le_div_iff₀ (by positivity : 0 < 2*w)]
  simpa only [f,integral_mul_const, integral_const_mul,fun x y => (pulse_pair hw x y).2,
    ← mul_div_assoc,div_mul_eq_mul_div,Finset.sum_div] using l

end Transfer
end
end

/-! Semidefinite -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset Matrix
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def qform (A : Matrix ι ι ℝ) (v : ι → ℝ) := ∑ i, v i*(A.mulVec v) i

def bathMatrix (x : ι → ℝ) (δ : ℝ) (K : ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => δ*K (x i-x j)

theorem bath_pos {K : ℝ → ℝ} (x v : ι → ℝ) {δ : ℝ} (p : 0 ≤ δ) (sk : Spectral K) :
    0 ≤ qform (bathMatrix x δ K) v := by
  obtain ⟨σ,fin,pos,rfl⟩ := sk
  by_cases h : σ = 0
  · subst σ
    simp [qform,bathMatrix,mulVec,dotProduct,line]
  have a : Inelastic σ := ⟨pos,h⟩
  let f (i j : ι) (w : ℝ) := v i*free w (x i-x j)*v j
  have i0 (i j : ι) : Integrable (f i j) σ :=
    ((line_int a (x i-x j)).const_mul (v i)).mul_const (v j)
  have r : 0 ≤ ∫ w, ∑ i, ∑ j, f i j w ∂σ := by
    apply integral_nonneg_of_ae
    filter_upwards [pos] with w hw
    exact gram_free x v hw
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => i0 i j))] at r
  have e (i : ι) : (∫ w, ∑ j, f i j w ∂σ) = ∑ j, ∫ w, f i j w ∂σ :=
    integral_finsetSum _ (fun j _ => i0 i j)
  simp_rw [e] at r
  apply (mul_nonneg p r).trans_eq
  simp only [qform,mulVec,dotProduct,bathMatrix,of_apply,Finset.mul_sum,f,
    integral_mul_const,integral_const_mul,line,free]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def gram (p : Ω → ℝ) (f : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ ω, p ω*f ω i*f ω j

theorem gram_vec (p : Ω → ℝ) (f : Ω → ι → ℝ) (v : ι → ℝ) (i : ι) :
    ((gram p f).mulVec v) i = ∑ ω, p ω*f ω i*dotProduct (f ω) v := by
  simp only [gram,mulVec,dotProduct,of_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

theorem gram_eq (p : Ω → ℝ) (f : Ω → ι → ℝ) (v : ι → ℝ) :
    qform (gram p f) v = ∑ ω, p ω*(dotProduct (f ω) v)^2 := by
  simp_rw [qform,gram_vec,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [sq,← mul_assoc]
  conv_rhs => lhs; rhs; unfold dotProduct
  rw [Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Transfer
end
end

/-! Inverse -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset Matrix
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

variable [DecidableEq ι]

theorem resolvent_inj {p : Ω → ℝ} {f : Ω → ι → ℝ} {D : Matrix ι ι ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (h : ∀ v, 0 ≤ qform D v) :
    Function.Injective (Matrix.toLin' (1+D * gram p f)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  rw [Matrix.toLin'_apply,add_mulVec,one_mulVec,← mulVec_mulVec] at hv
  have e : D.mulVec ((gram p f).mulVec v) = -v := eq_neg_of_add_eq_zero_right hv
  have l : qform (gram p f) v ≤ 0 := by
    have r := h ((gram p f).mulVec v)
    unfold qform at *
    rw [e] at r
    simpa [mul_comm,Finset.sum_neg_distrib] using r
  rw [gram_eq] at l
  have z := (sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (fun ω _ => mul_nonneg (hp ω) (sq_nonneg (dotProduct (f ω) v)))).mp
    (le_antisymm l (sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)))
  have r : (gram p f).mulVec v = 0 := by
    funext i
    rw [gram_vec]
    apply sum_eq_zero
    intro ω hw
    rcases mul_eq_zero.mp (z ω hw) with t|t
    · rw [t,zero_mul,zero_mul]
    · rw [sq_eq_zero_iff.mp t,mul_zero]
  simpa [r] using hv

theorem proper_matrix {p : Ω → ℝ} {f : Ω → ι → ℝ} {D : Matrix ι ι ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (h : ∀ v, 0 ≤ qform D v) :
    ∃! J : Matrix ι ι ℝ, gram p f = J + J*(D*gram p f) := by
  let Y := gram p f
  let L := 1+D*Y
  have i : Function.Injective (Matrix.toLin' L) := resolvent_inj hp h
  let e := LinearEquiv.ofBijective (Matrix.toLin' L) ⟨i,LinearMap.surjective_of_injective i⟩
  let M := Matrix.toLin'.symm e.symm.toLinearMap
  have l : M*L = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,show Matrix.toLin' M = _ from
      Matrix.toLin'.apply_symm_apply e.symm.toLinearMap]
    exact LinearMap.ext fun v => e.symm_apply_apply v
  have r : L*M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,show Matrix.toLin' M = _ from
      Matrix.toLin'.apply_symm_apply e.symm.toLinearMap]
    exact LinearMap.ext fun v => e.apply_symm_apply v
  have t (A : Matrix ι ι ℝ) : A + A*(D*gram p f) = A*L := by
    unfold L Y
    rw [mul_add,mul_one]
  refine ⟨Y*M,?_,fun A hA => ?_⟩
  · dsimp only; rw [t,mul_assoc,l,mul_one]
  · dsimp only at hA; rw [t] at hA
    change A = gram p f * M
    rw [hA,mul_assoc,r,mul_one]

end Transfer
end
end

/-! Chain -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
abbrev Spins (n : ℕ) := Fin (n+1) → Bool
variable {n : ℕ} {Γ δ : ℝ}

def spin (a : Spins n) (i : Fin (n+1)) : ℝ := if a i then 1 else -1

def weight (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Fin (n+1) → ℝ) (a : Spins n) :=
  (∏ j : Fin n, (1+Real.exp (-2*Γ*δ)*spin a j.castSucc*spin a j.succ)/2) *
  Real.exp (δ*h*(∑ i, spin a i) +
    δ^2/2 * ∑ i, ∑ j, spin a i*K (x i-x j)*spin a j)

def gibbs (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Fin (n+1) → ℝ) (a : Spins n) :=
  weight Γ δ h K x a / ∑ b : Spins n, weight Γ δ h K x b

theorem weight_pos (ha : 0 < Γ) (hd : 0 < δ) (h : ℝ) (K : ℝ → ℝ)
    (x : Fin (n+1) → ℝ) (a : Spins n) : 0 < weight Γ δ h K x a := by
  apply mul_pos _ (Real.exp_pos _)
  apply Finset.prod_pos
  intro j _
  have u : Real.exp (-2*Γ*δ) < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_mul,neg_mul]; exact neg_lt_zero.mpr (by positivity))
  have := Real.exp_pos (-2*Γ*δ)
  unfold spin
  split_ifs <;> linarith

theorem finite_law (ha : 0 < Γ) (hd : 0 < δ) (h : ℝ) (K : ℝ → ℝ)
    (x : Fin (n+1) → ℝ) :
    (∀ a : Spins n, 0 < gibbs Γ δ h K x a) ∧ (∑ a : Spins n, gibbs Γ δ h K x a) = 1 := by
  have p := weight_pos ha hd h K x
  have d := Finset.sum_pos (s := Finset.univ) (fun a _ => p a) Finset.univ_nonempty
  exact ⟨fun a => div_pos (p a) d,by unfold gibbs; rw [← Finset.sum_div,div_self d.ne']⟩

def centered (p : Spins n → ℝ) (a : Spins n) (i : Fin (n+1)) :=
  spin a i - ∑ b, p b * spin b i

def spinMatrix (Γ δ h : ℝ) (K : ℝ → ℝ) (x : Fin (n+1) → ℝ) :=
  gram (fun a => δ*gibbs Γ δ h K x a) (centered (gibbs Γ δ h K x))

theorem open_renewal (ha : 0 < Γ) (hd : 0 < δ) (h : ℝ) {K : ℝ → ℝ} (sk : Spectral K)
    (x : Fin (n+1) → ℝ) :
    ∃! J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      spinMatrix Γ δ h K x = J + J*(bathMatrix x δ K * spinMatrix Γ δ h K x) :=
  proper_matrix (fun a => mul_nonneg hd.le ((finite_law ha hd h K x).1 a).le)
    (fun v => bath_pos x v hd.le sk)

end Transfer
end
end

/-! Tight -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : ℝ}

variable {T : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (T n)]
omit [IsFiniteMeasure Q] [∀ n, IsFiniteMeasure (T n)] in
theorem total_limit
    (h : ∀ s, Tendsto (fun n => charFun (T n) s) atTop (𝓝 (charFun Q s))) :
    Tendsto (fun n => (T n).real univ) atTop (𝓝 (Q.real univ)) := by
  simpa only [charFun_zero,Function.comp_def,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp (h 0)

theorem smooth_limit
    (h : ∀ s, Tendsto (fun n => charFun (T n) s) atTop (𝓝 (charFun Q s)))
    (ha : 0 < a) :
    Tendsto (fun n => convTest (T n) a 0) atTop (𝓝 (convTest Q a 0)) := by
  obtain ⟨C,b⟩ := (total_limit h).bddAbove_range
  simp_rw [← wave_invert ha]
  refine tendsto_integral_of_dominated_convergence (fun s => C*free a s)
    (fun n => (wave_int ha 0).1) ((free_integral _ ha).1.const_mul _) ?_ ?_
  · intro n
    filter_upwards with s
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (show 0 ≤ free a s from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right ((wave_bound _ _).trans (b ⟨n,rfl⟩)) (Real.exp_pos _).le
  · filter_upwards with s
    simpa [wave,Function.comp_def] using
      ((Complex.continuous_re.tendsto _).comp (h s)).mul_const (free a s)

def away (v t : ℝ) := 1 - (1+(v*t)^2)⁻¹

theorem away_range (v t : ℝ) : away v t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (v*t)])),
    sub_le_self _ (by positivity)⟩

theorem away_integral (Q : Measure ℝ) [IsFiniteMeasure Q] {v : ℝ} (hv : 0 < v) :
    (∫ t, away v t ∂Q) = Q.real univ - (v⁻¹/2)*convTest Q v⁻¹ 0 := by
  have i : Integrable (fun t => (1+(v*t)^2)⁻¹) Q := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (v*t)])
  rw [show (∫ t, away v t ∂Q) = _ from integral_sub (integrable_const (1:ℝ)) i,
    integral_const,smul_eq_mul,mul_one,convTest,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [sub_zero,bump]
  field_simp

theorem away_zero (Q : Measure ℝ) [IsFiniteMeasure Q] :
    Tendsto (fun v => ∫ t, away v t ∂Q) (𝓝[>] 0) (𝓝 0) := by
  have q : (0:ℝ) = ∫ _t, (0:ℝ) ∂Q := by simp
  nth_rw 3 [q]
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0:ℝ)) (F := away) (f := fun t : ℝ => (0:ℝ)) (μ := Q) (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun v => Measurable.aestronglyMeasurable (by unfold away; fun_prop)
  · filter_upwards with v
    filter_upwards with t
    rw [Real.norm_of_nonneg (away_range v t).1]
    exact (away_range v t).2
  · filter_upwards with t
    have c : Continuous (fun v => away v t) := by
      unfold away
      fun_prop (disch := intros; positivity)
    simpa [away] using c.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto

end Transfer
end
end

/-! Escape -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : ℝ}

theorem char_tight {T : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (T n)]
    (h : ∀ s, Tendsto (fun n => charFun (T n) s) atTop (𝓝 (charFun Q s)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (T n).real {t | R < |t|} ≤ ε := by
  obtain ⟨v,hv,lt⟩ := (eventually_mem_nhdsWithin.and
    ((away_zero Q).eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)))).exists
  change 0 < v at hv
  have l : Tendsto (fun n => ∫ t, away v t ∂T n) atTop (𝓝 (∫ t, away v t ∂Q)) := by
    simp_rw [away_integral _ hv]
    exact (total_limit h).sub ((smooth_limit h (inv_pos.mpr hv)).const_mul _)
  refine ⟨v⁻¹,?_⟩
  filter_upwards [l.eventually (gt_mem_nhds lt)] with n hn
  have i : Integrable (away v) (T n) := by
    apply (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable
      (by unfold away; fun_prop))
    filter_upwards with t
    rw [Real.norm_of_nonneg (away_range _ _).1]
    exact (away_range _ _).2
  have e := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun t => (away_range v t).1) i (1/2)
  apply le_trans (measureReal_mono (μ := T n) (s₂ := {x | 1/2 ≤ away v x}) ?_) (by linarith)
  intro t ht
  change v⁻¹ < |t| at ht
  have s : 1 < v*|t| := by rwa [mul_comm,← inv_lt_iff_one_lt_mul₀ hv]
  have u : 2 ≤ 1+(v*t)^2 := by
    rw [mul_pow,← sq_abs t,← mul_pow]; nlinarith
  change 1/2 ≤ 1-(1+(v*t)^2)⁻¹
  linarith [one_div_le_one_div_of_le zero_lt_two u,one_div (1+(v*t)^2)]

end Transfer
end
end

/-! Uniform -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
variable {d : ℕ → ℕ} {x : ∀ n, Fin (d n) → ℝ}
  {A D : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {B s : ℝ} {z : ℂ}

def variation {ι : Type} [Fintype ι] (x : ι → ℝ) (J : Matrix ι ι ℝ) (i : ι) :=
  atoms (fun j => x j-x i) (fun j => |J i j|)

theorem pos_variation {ι : Type} [Fintype ι] (x : ι → ℝ) (J : Matrix ι ι ℝ) (i : ι) :
    posRow x J i ≤ variation x J i := by
  apply sum_le_sum
  intro j _
  apply Measure.le_iff.mpr
  intro S _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_abs_self _)) _

theorem var_eval {ι : Type} [Fintype ι] (x : ι → ℝ) (J : Matrix ι ι ℝ) (i : ι)
    (S : Set ℝ) [DecidablePred (· ∈ S)] :
    (variation x J i).real S = ∑ j, if x j-x i ∈ S then |J i j| else 0 := by
  rw [measureReal_def,variation,atoms, Measure.finsetSum_apply]
  simp_rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
  rw [ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro j _
    split <;> next h => simp [h,ENNReal.toReal_ofReal (abs_nonneg _)]
  · intro j _
    simp only [Set.indicator]
    split <;> simp

theorem envelope_bounds {T : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (T n)]
    {Q : Measure ℝ} [IsFiniteMeasure Q]
    (dom : ∀ n i, variation (x n) (A n) i ≤ T n)
    (h : ∀ s, Tendsto (fun n => charFun (T n) s) atTop (𝓝 (charFun Q s))) :
    (∃ C, RowBound A C) ∧ Tails x A := by
  have l (n : ℕ) (i : Fin (d n)) (S : Set ℝ) :
      (variation (x n) (A n) i).real S ≤ (T n).real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) (dom n i S)
  constructor
  · obtain ⟨C,b⟩ := (total_limit h).bddAbove_range
    refine ⟨C,fun n i => ?_⟩
    have r := (l n i Set.univ).trans (b ⟨n,rfl⟩)
    simpa [var_eval] using r
  · intro L ε he
    obtain ⟨R,r⟩ := char_tight h he
    refine ⟨R+L,?_⟩
    filter_upwards [r] with n hn
    intro i hi
    have t := (l n i _).trans hn
    rw [var_eval] at t
    apply le_trans _ t
    apply sum_le_sum
    intro j _
    simp only [Set.mem_ofPred]
    split_ifs with p q
    · exact le_rfl
    · have e := abs_add_le (x n j-x n i) (x n i)
      rw [sub_add_cancel] at e
      linarith
    · exact abs_nonneg _
    · exact le_rfl

end Transfer
end
end

/-! Envelope -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

theorem charge_finite {Γ : ℝ} {K : ℝ → ℝ} (ha : 0 < Γ) (sk : Spectral K)
    (ki : Integrable K) (kg : (∫ t, K t) < Γ)
    {M : ℕ → Measure Record}
    (path : ∀ q, (M q).map (fun z => z.2.2) ≤ paths Γ K q)
    (loc : ∀ q, ∀ᵐ z ∂M q, localize q z) :
    IsFiniteMeasure (Measure.sum (fun q => charge Γ K q (M q))) := by
  obtain ⟨km,kn⟩ := spectral_basic sk
  have w : Weight (fun _ => 1) :=
    ⟨measurable_const,fun _ => zero_le_one,fun _ => rfl,by simp⟩
  have h (a : ℝ) (p : 0 < a) : cost (fun _ => 1) (lengths (free a)) (2/a) := by
    apply length_cost (f := free a) w (by unfold free; fun_prop) (fun _ => (Real.exp_pos _).le)
    · simpa only [one_mul] using (free_integral a p).1
    · simp only [one_mul,(free_integral a p).2,le_refl]
  let k := ∫ t, K t
  have kc : cost (fun _ => 1) (lengths K) k :=
    length_cost w km kn (by simpa only [one_mul] using ki) (by simp [k])
  have kp : 0 ≤ k := integral_nonneg kn
  have l : k*(2/(2*Γ)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    unfold k; linarith
  let θ := (1+k*(2/(2*Γ)))/2
  have tl : θ < 1 := by unfold θ; linarith
  have pt : 0 < θ := by unfold θ; positivity
  have r := path_budget ha ki kn w (h _ (by positivity)) kc (h _ ha)
    (by unfold θ; linarith : k*(2/(2*Γ)) ≤ θ)
  let Q := Measure.sum (fun q => charge Γ K q (M q))
  have d : Diagram Γ K (fun _ : Unit => Q) := fun _ => ⟨M,path,loc,le_rfl⟩
  have lb (z : ℝ) : K z ≤ K 0 := by
    obtain ⟨τ,fin,p,e⟩ := sk
    rw [e]
    by_cases t : τ = 0
    · simp [t,line]
    simpa [line] using line_bound (μ := τ) ⟨p,t⟩ z
  let C := 1024*(1+K 0)
  have cp : 0 ≤ C := by have := kn 0; unfold C; positivity
  have u (n : ℕ) (z : Record) (_h : localize n z) :
      fee Γ K n z * 1 ≤ C*((n:ℝ)+1)^7*1 := by
    have e : free Γ z.2.1 ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    unfold fee C
    rw [mul_right_comm 1024 (1+K 0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add e (lb _))
      (by positivity)) zero_le_one
  have z := (diagram_bound (f := fun _ => 1) d km kn w measurable_const
    (fun _ => zero_le_one) cp (by positivity) pt tl r u ()).1
  exact (integrable_const_iff.mp z).resolve_left one_ne_zero

end Transfer
end
end

/-! Open -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

structure Grid where
  edges : ℕ → ℕ
  root : ∀ n, Fin (edges n + 1)
  step : ℕ → ℝ
  pos : ∀ n, 0 < step n
  fine : Tendsto step atTop (𝓝 0)
  left : Tendsto (fun n => step n * (root n).val) atTop atTop
  right : Tendsto (fun n => step n * ((edges n : ℝ)-(root n).val)) atTop atTop

def site (g : Grid) (n : ℕ) (i : Fin (g.edges n+1)) :=
  g.step n * ((i.val:ℝ) - (g.root n).val)
def finiteSpin (g : Grid) (Γ h : ℝ) (K : ℝ → ℝ) (n : ℕ) :=
  spinMatrix Γ (g.step n) h K (site g n)
def finiteBath (g : Grid) (K : ℝ → ℝ) (n : ℕ) :=
  bathMatrix (site g n) (g.step n) K

variable {Γ : ℝ} {K : ℝ → ℝ}
def finiteProper (g : Grid) (a : 0 < Γ) (sk : Spectral K) (h : ℝ) (n : ℕ) :=
  Classical.choose (open_renewal a (g.pos n) h sk (site g n)).exists

theorem grid_renewal (g : Grid) (a : 0 < Γ) (sk : Spectral K) (h : ℝ) (n : ℕ) :
    finiteSpin g Γ h K n = finiteProper g a sk h n + finiteProper g a sk h n *
      (finiteBath g K n * finiteSpin g Γ h K n) :=
  Classical.choose_spec (open_renewal a (g.pos n) h sk (site g n)).exists

/-- Unweighted envelope construction still needed for the open Gibbs matrices.
    Candidates can be chosen separately at each bias. -/
def MarkedBound (g : Grid) (a : 0 < Γ) (sk : Spectral K) (h : ℝ) :=
  ∃ (U : ℕ → Measure ℝ) (M : ℕ → Measure Record),
    (∀ n, IsFiniteMeasure (U n)) ∧
    (∀ n i, variation (site g n) (finiteProper g a sk h n) i ≤ U n) ∧
    (∀ q, (M q).map (fun z => z.2.2) ≤ paths Γ K q) ∧
    (∀ q, ∀ᵐ z ∂M q, localize q z) ∧
    ∀ s, Tendsto (fun n => charFun (U n) s) atTop
      (𝓝 (charFun (Measure.sum (fun q => charge Γ K q (M q))) s))

/-- The free comparison and the two interior row limits are kept separate
    from the proper row work. -/
structure LocalInput (g : Grid) (Γ h : ℝ) (K G : ℝ → ℝ) : Prop where
  freeBound : Comparison Γ K G
  spin : ∀ s, Interior (site g) (finiteSpin g Γ h K) s (mc (dm G) s)
  bath : ∀ s, Interior (site g) (finiteBath g K) s (mc (dm K) s)
  yb : ∃ B, RowBound (finiteSpin g Γ h K) B
  db : ∃ B, RowBound (finiteBath g K) B
  dt : Tails (site g) (finiteBath g K)

theorem assemble_mesh {g : Grid} {h : ℝ} {G : ℝ → ℝ} {a : 0 < Γ} {sk : Spectral K}
    (ki : Integrable K) (kg : (∫ t, K t) < Γ) (l : LocalInput g Γ h K G) (m : MarkedBound g a sk h) : Nonempty (Mesh Γ K G) := by
  obtain ⟨U,M,uf,dom,path,loc,lim⟩ := m
  have fin := charge_finite a sk ki kg path loc
  obtain ⟨⟨J,jb⟩,jt⟩ := envelope_bounds dom lim
  obtain ⟨Y,yb⟩ := l.yb
  obtain ⟨D,db⟩ := l.db
  let B := max 1 (max J (max Y D))
  have j : J ≤ B := le_max_of_le_right (le_max_left _ _)
  have y : Y ≤ B := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have d : D ≤ B := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  exact ⟨⟨fun n => g.edges n + 1,site g,g.root,finiteSpin g Γ h K,finiteBath g K,
    finiteProper g a sk h,B,le_max_left _ _,by simp [site],l.spin,l.bath,
    fun n i => (yb n i).trans y,fun n i => (db n i).trans d,fun n i => (jb n i).trans j,
    l.dt,jt,grid_renewal g a sk h,U,uf,fun n => (pos_variation _ _ _).trans (dom n _),
    M,path,loc,fin,lim⟩⟩

end Transfer
end
end

/-! Conclusion -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]

/-- Remaining finite-volume and line comparison interfaces are explicit.
    No hypothesis refers to moments or tilted tests. -/
theorem gibbs_branches
    {F : ℂ → H → ℂ} {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (joint : Measurable (Function.uncurry G)) (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (rem : Removal G K σ)
    (complexAxis : 0 < α → Channel μ α ν F)
    (g : Grid) (bias : H → ℝ)
    (lineControl : ∀ i, LocalInput g Γ (bias i) K (G i))
    (marked : ∀ i, MarkedBound g ha sk (bias i)) :
    loading ν (susc G) α ≤ 1 ∧ μ {0} = 0 ∧
    (loading ν (susc G) α < 1 → Gap μ ∧ ExpMoment μ) ∧
    (0 < α →
      (∀ z : ℂ, 0 < z.im → (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖response μ z‖ ≤ 1/Real.sqrt α) ∧
      μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
      μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
      (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α))) ∧
      ∀ w : ℝ, μ {w} = 0) ∧
    (loading ν (susc G) α = 1 →
      let B := coefficient ν (susc G) (fun i => slope (proper (σ i))) (half (dm N)) α
      0 < B ∧
      Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi))) := by
  exact from_open_rows I c j hc hj hn hk hα a joint mean gi sk ki ha kg
    (fun i => (lineControl i).freeBound) rem complexAxis
    (fun i => assemble_mesh ki kg (lineControl i) (marked i))

end Transfer
end
end

/-! Geometry -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
def intervalDistance (a r : ℝ) := max 0 (max (min 0 a-r) (r-max 0 a))
def smear (Γ a r : ℝ) := 2*Real.exp (-2*Γ*intervalDistance a r)

theorem smear_bound {Γ : ℝ} (h : 0 ≤ Γ) (a r : ℝ) :
    free (2*Γ) a * smear Γ a r ≤ 2*free Γ a*free Γ r := by
  have d : |r| ≤ |a| + intervalDistance a r := by
    unfold intervalDistance
    rcases le_total 0 a with t|t
    · rw [abs_of_nonneg t,min_eq_left t,max_eq_right t]
      apply abs_le.mpr
      constructor <;> linarith [le_max_right (0:ℝ) (max (0-r) (r-a)),
        le_max_left (0-r) (r-a),le_max_right (0-r) (r-a)]
    · rw [abs_of_nonpos t,min_eq_right t,max_eq_left t]
      apply abs_le.mpr
      constructor <;> linarith [le_max_right (0:ℝ) (max (a-r) (r-0)),
        le_max_left (a-r) (r-0),le_max_right (a-r) (r-0)]
  unfold free smear
  rw [mul_left_comm _ (2:ℝ),mul_assoc (2:ℝ),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [Real.exp_le_exp]
  have p : 0 ≤ intervalDistance a r := le_max_left _ _
  nlinarith [mul_le_mul_of_nonneg_left d h]

theorem largest_sum {ι : Type} (I : Finset ι) (f : ι → ℝ) {x z : ℝ} {n ℓ : ℕ}
    (e : x = ∑ i ∈ I, f i) (c : I.card = 2*ℓ+1) (l : ℓ ≤ n+1)
    (maximal : ∀ i ∈ I, |f i| ≤ |z|) :
    |x| ≤ span n * |z| := by
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum maximal).trans
  rw [sum_const,c,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold span
  push_cast
  linarith [show (ℓ:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast l,show (0:ℝ) ≤ n by positivity]

theorem retained_free {x z W S : ℝ} {n : ℕ} (l : |x| ≤ span n*|z|)
    (e : x = z+W) (b : |z|+|W| ≤ S) : localize n (x,z,S) := by
  exact ⟨l,e.symm ▸ (abs_add_le z W).trans b,by simpa using
    (le_add_of_nonneg_right (abs_nonneg W)).trans b⟩

theorem retained_bath {x z W V D r s U S : ℝ} {n : ℕ} (l : |x| ≤ span n*|z|)
    (e : x = D+W) (cut : D = z+V) (bond : D+s-r = U)
    (b : |W|+|V|+|r|+|s|+|U| ≤ S) : localize n (x,z,S) := by
  have q : |D| ≤ |U|+|r|+|s| := by
    rw [show D = U+r-s by linarith]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  refine ⟨l,?_,?_⟩
  · change |x| ≤ S
    rw [e]
    linarith [abs_add_le D W,abs_nonneg V]
  · change |z| ≤ S
    rw [show z = D-V by linarith]
    linarith [abs_sub D V,abs_nonneg W]

end Transfer
end
end

/-! Counting -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

open Finset
/-- l cuts, at most (l+1)^2 choices of the straddling pair, interval cost,
    the two smears, and the coefficient of order m in the noise kernel. -/
def markedCost (l m : ℕ) : ℝ :=
  (l:ℝ)*((l:ℝ)+1)^2*(2*((l:ℝ)+1)^2)*4*((m:ℝ)+1)

theorem choice_count (q : ℕ) :
    ((q:ℝ)+1) + (∑ m ∈ range (q+1), markedCost (q+1-m) m) ≤
      1024*((q:ℝ)+1)^7 := by
  let a := (q:ℝ)+1
  have u : 1 ≤ a := le_add_of_nonneg_left (by positivity)
  have p : 0 < a := by linarith
  have t (m : ℕ) (hm : m ∈ range (q+1)) : markedCost (q+1-m) m ≤ 128*a^6 := by
    have h := mem_range.mp hm
    have r : (↑(q+1-m):ℝ) ≤ a := by unfold a; exact_mod_cast Nat.sub_le (q+1) m
    have s : (↑(q+1-m):ℝ)+1 ≤ 2*a := by linarith
    have j : (m:ℝ)+1 ≤ a := by unfold a; exact_mod_cast (show m+1 ≤ q+1 by omega)
    unfold markedCost
    calc
      _ ≤ a*(2*a)^2*(2*(2*a)^2)*4*a := by gcongr
      _ = _ := by ring
  apply (add_le_add (le_refl a) (sum_le_sum t)).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change a+a*(128*a^6) ≤ 1024*a^7
  have r : a ≤ a^7 := by simpa using (pow_le_pow_right₀ u (by decide : 1 ≤ (7:ℕ)))
  nlinarith

end Transfer
end
end

/-! AllBias -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

/-- The two separate estimates, with no averaging or loading assumption. -/
theorem all_bias_transfer {Γ : ℝ} {K : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {σ : ℝ → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]
    (ha : 0 < Γ) (sk : Spectral K) (ki : Integrable K) (kg : (∫ t, K t) < Γ)
    (sg : ∀ h, Spectral (G h)) (rem : Removal G K σ)
    (g : Grid) (l : ∀ h, LocalInput g Γ h K (G h))
    (m : ∀ h, MarkedBound g ha sk h) :
    (∀ h s, mc (proper (σ h)) s = stieltjes (σ h) s) ∧
    (∀ h, dm (G h) = proper (σ h) + proper (σ h) ∗ (dm K ∗ dm (G h))) ∧
    (∀ γ p : ℝ, 1 ≤ γ → 0 < p → p < 2*γ-1 → Decay K γ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h, cost (fun t => 1+|t|^p) (proper (σ h)) C) ∧
    CappedTransfer K (fun h => proper (σ h)) Γ := by
  obtain ⟨km,kn⟩ := spectral_basic sk
  have f (h : ℝ) := spectral_basic (sg h)
  have e (h : ℝ) := series_estimate ha ki kn kg (f h).1 (f h).2 (l h).freeBound
  have q (h : ℝ) := proper_data (rem h).1
  have pf (h : ℝ) := (q h).1
  have renew (h : ℝ) := renew_from_removal (sg h) sk (f h).1 (e h).1 (f h).2
    km ki kn (rem h).1 (rem h).2
  have d : Diagram Γ K (fun h => proper (σ h)) := by
    intro h
    obtain ⟨w⟩ := assemble_mesh ki kg (l h) (m h)
    exact ⟨w.marked,w.path,w.loc,finite_to_line w (sg h) sk (e h).1 ki (rem h).1 (rem h).2⟩
  have start : Decay K 1 := by
    obtain ⟨τ,t,pos,h⟩ := sk
    subst K
    by_cases z : τ = 0
    · exact ⟨0,le_rfl,by simp [z,line]⟩
    exact line_start ⟨pos,z⟩ (spectral_integral pos ki).1
  refine ⟨fun h => (q h).2.2,renew,?_,diagram_capped ha km ki kn pf start d⟩
  intro γ p hγ hp hu dk
  obtain ⟨C,hC,b⟩ := diagram_poly ha km ki kn kg d γ p hγ hp hu dk
  refine ⟨(Γ-(∫ t, K t))⁻¹+C,add_nonneg (inv_pos.mpr (sub_pos.mpr kg)).le hC,fun h => ?_⟩
  have := dm_finite (e h).1 (f h).2
  have i : proper (σ h) ≤ dm (G h) := by rw [renew]; exact Measure.le_add_right le_rfl
  have y : (∫ _, (1:ℝ) ∂proper (σ h)) ≤ ∫ _, (1:ℝ) ∂dm (G h) :=
    integral_mono_measure i (ae_of_all _ fun _ => zero_le_one) (integrable_const _)
  rw [dm_int (f h).1 (f h).2] at y
  simp only [one_mul] at y
  exact ⟨(integrable_const _).add (b h).1,by
    rw [integral_add (integrable_const _) (b h).1]
    exact add_le_add (y.trans (e h).2) (b h).2⟩

end Transfer
end
end

/-! Coefficient -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type}
variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]

theorem unscale (i : H) (pos : ∀ᵐ w ∂σ i, 0 < w)
    (p : Tendsto (fun s => jump (proper (σ i)) s/s^2)
      (𝓝[>] 0) (𝓝 (slope (proper (σ i))))) :
    Tendsto (fun s => ((stieltjes (σ i) s)⁻¹ - (stieltjes (σ i) 0)⁻¹)/s^2)
      (𝓝[>] 0) (𝓝 (slope (proper (σ i)))) ∧
    slope (proper (σ i)) = (∫ t, t^2 ∂proper (σ i))/(2*(stieltjes (σ i) 0)^2) := by
  have t := (proper_data pos).2.2
  have e : stieltjes (σ i) 0 = mass (proper (σ i)) := by rw [← t];simp [mc,mass]
  rw [e]
  constructor
  · simp_rw [← t]
    exact p
  · rw [slope,half,div_div]

end Transfer
end
end

/-! MarginalResult -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive
open scoped ENNReal
namespace Transfer

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k Γ α : ℝ}
  {G : H → ℝ → ℝ} {P : H → Measure ℝ} {N K : ℝ → ℝ} {J : ℝ → H → ℝ}

variable {σ : H → Measure ℝ} [∀ i, IsFiniteMeasure (σ i)]
theorem gibbs_coefficient
    {ι : Type} (I : Finset ι) (c : ι → ℝ) (j : ι → ℕ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hj : ∀ i ∈ I, 2 ≤ j i)
    (hn : ∀ t, N t = ∑ i ∈ I, c i * line μ t ^ j i)
    (hk : ∀ t, K t = α * line μ t + N t) (hα : 0 ≤ α)
    (a : Inelastic μ)
    (joint : Measurable (Function.uncurry G)) (mean : ∀ t, (∫ i, G i t ∂ν) = line μ t)
    (gi : ∀ i, Spectral (G i)) (sk : Spectral K) (ki : Integrable K)
    (ha : 0 < Γ) (kg : (∫ t, K t) < Γ)
    (rem : Removal G K σ)
    (g : Grid) (bias : H → ℝ)
    (lineControl : ∀ i, LocalInput g Γ (bias i) K (G i))
    (marked : ∀ i, MarkedBound g ha sk (bias i))
    (r : loading ν (susc G) α = 1) :
    let A := fun i => slope (proper (σ i))
    let N₂ := half (dm N)
    let B := coefficient ν (susc G) A N₂ α
    UniformMoment (fun i => proper (σ i)) 2 ∧
    UniformMoment (fun i => proper (σ i)) (5/2) ∧
    (∀ i, 0 < susc G i →
      0 < A i ∧
      Tendsto (fun s => ((stieltjes (σ i) s)⁻¹ - (stieltjes (σ i) 0)⁻¹)/s^2)
        (𝓝[>] 0) (𝓝 (A i)) ∧
      A i = (∫ t, t^2 ∂proper (σ i))/(2*(stieltjes (σ i) 0)^2)) ∧
    Integrable (fun t => t^2*N t) ∧ N₂ = (∫ t, t^2*N t)/2 ∧
    Integrable (fun i => susc G i ^ 2 * (A i + N₂)) ν ∧
    0 < α^2 * (∫ i, susc G i ^ 3 ∂ν) ∧
    0 < B ∧ B^2 = (∫ i, susc G i ^ 2 * (A i + N₂) ∂ν)/(α^2 * ∫ i, susc G i ^ 3 ∂ν) ∧
    Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) := by
  have bd := fun i => (lineControl i).freeBound
  obtain ⟨z,u0⟩ := construct_stationary joint mean gi sk ki ha kg bd rem
  have row := from_mesh z gi sk ki rem (fun i => assemble_mesh ki kg (lineControl i) (marked i))
  have st := (make_static z (inv_pos.mpr (sub_pos.mpr kg)).le (ae_of_all _ u0)).1
  have b := poly_bath a st.time hα I c j hc hj hn hk
  obtain ⟨d,_,_,_,q⟩ := line_inputs a z b gi sk ha kg u0 row
  obtain ⟨m,pt,ni,nh,t,w⟩ := q r
  obtain ⟨p,x,y⟩ := coeff_pos d m r
  obtain ⟨pos,l⟩ := critical_slope d m r
  exact ⟨t,w,fun i hi => ⟨(pt i hi).1,unscale i (rem i).1 (pt i hi).2⟩,ni,nh,m.finite,
    by positivity,pos,Real.sq_sqrt (by positivity),l⟩

end Transfer
end
end

#print Transfer.Bath
#print Transfer.Stationary
#print Transfer.Weight
#print Transfer.Blocks
#print Transfer.Clocks
#print Transfer.Mesh
#print Transfer.Grid
#print Transfer.LocalInput
#check Transfer.dm_finite
#print axioms Transfer.dm_finite
#check Transfer.dm_int
#print axioms Transfer.dm_int
#check Transfer.dm_integrable
#print axioms Transfer.dm_integrable
#check Transfer.cap_sub
#print axioms Transfer.cap_sub
#check Transfer.cap_pos
#print axioms Transfer.cap_pos
#check Transfer.cap_ge
#print axioms Transfer.cap_ge
#check Transfer.cap_upper
#print axioms Transfer.cap_upper
#check Transfer.inc_upper
#print axioms Transfer.inc_upper
#check Transfer.weight_int
#print axioms Transfer.weight_int
#check Transfer.weight_nn
#print axioms Transfer.weight_nn
#check Transfer.weight_conv
#print axioms Transfer.weight_conv
#check Transfer.renewal_cap
#print axioms Transfer.renewal_cap
#check Transfer.line_bound
#print axioms Transfer.line_bound
#check Transfer.first_bound
#print axioms Transfer.first_bound
#check Transfer.poly_bath
#print axioms Transfer.poly_bath
#check Transfer.bath_nn
#print axioms Transfer.bath_nn
#check Transfer.bath_meas
#print axioms Transfer.bath_meas
#check Transfer.bath_int
#print axioms Transfer.bath_int
#check Transfer.bath_slope
#print axioms Transfer.bath_slope
#check Transfer.ave_int
#print axioms Transfer.ave_int
#check Transfer.mass_conv
#print axioms Transfer.mass_conv
#check Transfer.pmass
#print axioms Transfer.pmass
#check Transfer.fast_cap
#print axioms Transfer.fast_cap
#check Transfer.trial_from_line
#print axioms Transfer.trial_from_line
#check Transfer.cosine_id
#print axioms Transfer.cosine_id
#check Transfer.sinc_sq
#print axioms Transfer.sinc_sq
#check Transfer.cos_power
#print axioms Transfer.cos_power
#check Transfer.mc_int
#print axioms Transfer.mc_int
#check Transfer.dec_eq
#print axioms Transfer.dec_eq
#check Transfer.dec_nn
#print axioms Transfer.dec_nn
#check Transfer.dec_bound
#print axioms Transfer.dec_bound
#check Transfer.moment_two
#print axioms Transfer.moment_two
#check Transfer.dec_limit
#print axioms Transfer.dec_limit
#check Transfer.jump_limit
#print axioms Transfer.jump_limit
#check Transfer.tail_int
#print axioms Transfer.tail_int
#check Transfer.decay_moment
#print axioms Transfer.decay_moment
#check Transfer.line_start
#print axioms Transfer.line_start
#check Transfer.bath_decay
#print axioms Transfer.bath_decay
#check Transfer.decay_from_loss
#print axioms Transfer.decay_from_loss
#check Transfer.jump_safe
#print axioms Transfer.jump_safe
#check Transfer.split_shift
#print axioms Transfer.split_shift
#check Transfer.shift_estimate
#print axioms Transfer.shift_estimate
#check Transfer.critical_floor
#print axioms Transfer.critical_floor
#check Transfer.marginal_power
#print axioms Transfer.marginal_power
#check Transfer.uniform_decrement
#print axioms Transfer.uniform_decrement
#check Transfer.advance
#print axioms Transfer.advance
#check Transfer.bootstrap
#print axioms Transfer.bootstrap
#check Transfer.no_proper_atom
#print axioms Transfer.no_proper_atom
#check Transfer.half_pos
#print axioms Transfer.half_pos
#check Transfer.supply
#print axioms Transfer.supply
#check Transfer.walk_zero
#print axioms Transfer.walk_zero
#check Transfer.walk_next
#print axioms Transfer.walk_next
#check Transfer.cost_conv
#print axioms Transfer.cost_conv
#check Transfer.cost_add
#print axioms Transfer.cost_add
#check Transfer.length_cost
#print axioms Transfer.length_cost
#check Transfer.walk_cost
#print axioms Transfer.walk_cost
#check Transfer.geometric
#print axioms Transfer.geometric
#check Transfer.price_nn
#print axioms Transfer.price_nn
#check Transfer.charge_bound
#print axioms Transfer.charge_bound
#check Transfer.diagram_bound
#print axioms Transfer.diagram_bound
#check Transfer.free_integral
#print axioms Transfer.free_integral
#check Transfer.free_decay
#print axioms Transfer.free_decay
#check Transfer.path_budget
#print axioms Transfer.path_budget
#check Transfer.cap_weight
#print axioms Transfer.cap_weight
#check Transfer.free_cap
#print axioms Transfer.free_cap
#check Transfer.sum_decay
#print axioms Transfer.sum_decay
#check Transfer.local_cap
#print axioms Transfer.local_cap
#check Transfer.diagram_capped
#print axioms Transfer.diagram_capped
#check Transfer.tilt_weight
#print axioms Transfer.tilt_weight
#check Transfer.tilt_one_int
#print axioms Transfer.tilt_one_int
#check Transfer.tilt_bound
#print axioms Transfer.tilt_bound
#check Transfer.bill_limit
#print axioms Transfer.bill_limit
#check Transfer.bill_cost
#print axioms Transfer.bill_cost
#check Transfer.local_power
#print axioms Transfer.local_power
#check Transfer.diagram_poly
#print axioms Transfer.diagram_poly
#check Transfer.free_cos
#print axioms Transfer.free_cos
#check Transfer.spectral_integral
#print axioms Transfer.spectral_integral
#check Transfer.axis_sign
#print axioms Transfer.axis_sign
#check Transfer.spectral_sine
#print axioms Transfer.spectral_sine
#check Transfer.conv_cos
#print axioms Transfer.conv_cos
#check Transfer.proper_cos
#print axioms Transfer.proper_cos
#check Transfer.proper_sign
#print axioms Transfer.proper_sign
#check Transfer.cos_average
#print axioms Transfer.cos_average
#check Transfer.make_static
#print axioms Transfer.make_static
#check Transfer.dec_bath
#print axioms Transfer.dec_bath
#check Transfer.subtraction
#print axioms Transfer.subtraction
#check Transfer.make_dyson
#print axioms Transfer.make_dyson
#check Transfer.full_moment
#print axioms Transfer.full_moment
#check Transfer.line_inputs
#print axioms Transfer.line_inputs
#check Transfer.from_line_and_diagram
#print axioms Transfer.from_line_and_diagram
#check Transfer.finite_renewal
#print axioms Transfer.finite_renewal
#check Transfer.abel
#print axioms Transfer.abel
#check Transfer.interval_weights
#print axioms Transfer.interval_weights
#check Transfer.pref_eq
#print axioms Transfer.pref_eq
#check Transfer.pref_unit
#print axioms Transfer.pref_unit
#check Transfer.interval_unit
#print axioms Transfer.interval_unit
#check Transfer.residual_bound
#print axioms Transfer.residual_bound
#check Transfer.cut_residual
#print axioms Transfer.cut_residual
#check Transfer.cut_bound
#print axioms Transfer.cut_bound
#check Transfer.exact_cut
#print axioms Transfer.exact_cut
#check Transfer.link_blocks
#print axioms Transfer.link_blocks
#check Transfer.covariance_cut
#print axioms Transfer.covariance_cut
#check Transfer.clock_recurrence
#print axioms Transfer.clock_recurrence
#check Transfer.link_slope
#print axioms Transfer.link_slope
#check Transfer.proper_meas
#print axioms Transfer.proper_meas
#check Transfer.proper_nn
#print axioms Transfer.proper_nn
#check Transfer.proper_data
#print axioms Transfer.proper_data
#check Transfer.char_int
#print axioms Transfer.char_int
#check Transfer.char_add
#print axioms Transfer.char_add
#check Transfer.char_even
#print axioms Transfer.char_even
#check Transfer.renew_from_removal
#print axioms Transfer.renew_from_removal
#check Transfer.series_zero
#print axioms Transfer.series_zero
#check Transfer.series_next
#print axioms Transfer.series_next
#check Transfer.dm_total
#print axioms Transfer.dm_total
#check Transfer.conv_total
#print axioms Transfer.conv_total
#check Transfer.series_estimate
#print axioms Transfer.series_estimate
#check Transfer.spectral_basic
#print axioms Transfer.spectral_basic
#check Transfer.construct_stationary
#print axioms Transfer.construct_stationary
#check Transfer.conditional_branches
#print axioms Transfer.conditional_branches
#check Transfer.wave_eq
#print axioms Transfer.wave_eq
#check Transfer.wave_bound
#print axioms Transfer.wave_bound
#check Transfer.wave_int
#print axioms Transfer.wave_int
#check Transfer.wave_invert
#print axioms Transfer.wave_invert
#check Transfer.smooth_order
#print axioms Transfer.smooth_order
#check Transfer.bump_one
#print axioms Transfer.bump_one
#check Transfer.bump_scale
#print axioms Transfer.bump_scale
#check Transfer.bump_int
#print axioms Transfer.bump_int
#check Transfer.test_eq
#print axioms Transfer.test_eq
#check Transfer.test_smooth
#print axioms Transfer.test_smooth
#check Transfer.approximation
#print axioms Transfer.approximation
#check Transfer.fourier_order
#print axioms Transfer.fourier_order
#check Transfer.phase_norm
#print axioms Transfer.phase_norm
#check Transfer.row_product
#print axioms Transfer.row_product
#check Transfer.row_error
#print axioms Transfer.row_error
#check Transfer.atoms_finite
#print axioms Transfer.atoms_finite
#check Transfer.char_atoms
#print axioms Transfer.char_atoms
#check Transfer.signed_row
#print axioms Transfer.signed_row
#check Transfer.row_norm
#print axioms Transfer.row_norm
#check Transfer.row_transport
#print axioms Transfer.row_transport
#check Transfer.interior_product
#print axioms Transfer.interior_product
#check Transfer.product_bound
#print axioms Transfer.product_bound
#check Transfer.residual_limit
#print axioms Transfer.residual_limit
#check Transfer.signed_limit
#print axioms Transfer.signed_limit
#check Transfer.signed_order
#print axioms Transfer.signed_order
#check Transfer.finite_to_line
#print axioms Transfer.finite_to_line
#check Transfer.from_mesh
#print axioms Transfer.from_mesh
#check Transfer.from_open_rows
#print axioms Transfer.from_open_rows
#check Transfer.pulse_pair
#print axioms Transfer.pulse_pair
#check Transfer.gram_free
#print axioms Transfer.gram_free
#check Transfer.bath_pos
#print axioms Transfer.bath_pos
#check Transfer.gram_vec
#print axioms Transfer.gram_vec
#check Transfer.gram_eq
#print axioms Transfer.gram_eq
#check Transfer.resolvent_inj
#print axioms Transfer.resolvent_inj
#check Transfer.proper_matrix
#print axioms Transfer.proper_matrix
#check Transfer.weight_pos
#print axioms Transfer.weight_pos
#check Transfer.finite_law
#print axioms Transfer.finite_law
#check Transfer.open_renewal
#print axioms Transfer.open_renewal
#check Transfer.total_limit
#print axioms Transfer.total_limit
#check Transfer.smooth_limit
#print axioms Transfer.smooth_limit
#check Transfer.away_range
#print axioms Transfer.away_range
#check Transfer.away_integral
#print axioms Transfer.away_integral
#check Transfer.away_zero
#print axioms Transfer.away_zero
#check Transfer.char_tight
#print axioms Transfer.char_tight
#check Transfer.pos_variation
#print axioms Transfer.pos_variation
#check Transfer.var_eval
#print axioms Transfer.var_eval
#check Transfer.envelope_bounds
#print axioms Transfer.envelope_bounds
#check Transfer.charge_finite
#print axioms Transfer.charge_finite
#check Transfer.grid_renewal
#print axioms Transfer.grid_renewal
#check Transfer.assemble_mesh
#print axioms Transfer.assemble_mesh
#check Transfer.gibbs_branches
#print axioms Transfer.gibbs_branches
#check Transfer.smear_bound
#print axioms Transfer.smear_bound
#check Transfer.largest_sum
#print axioms Transfer.largest_sum
#check Transfer.retained_free
#print axioms Transfer.retained_free
#check Transfer.retained_bath
#print axioms Transfer.retained_bath
#check Transfer.choice_count
#print axioms Transfer.choice_count
#check Transfer.all_bias_transfer
#print axioms Transfer.all_bias_transfer
#check Transfer.unscale
#print axioms Transfer.unscale
#check Transfer.gibbs_coefficient
#print axioms Transfer.gibbs_coefficient
#print Transfer.Removal
#print Transfer.MarkedBound
#print Transfer.Comparison
#print Transfer.Spectral
#print Transfer.Diagram
#print Transfer.CappedTransfer
#print Transfer.PolyTransfer
#print Transfer.Interior
#print Transfer.Tails
#print Transfer.RowBound
#check Passive.analytic_branches
