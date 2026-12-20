module
public import SKCloneRetainedLimit
public import SKClonePhysicalWindowEntry
public import SKStaticL2
public import SKScalarPanel
public import SKTopClock
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators RealInnerProductSpace
namespace SK

theorem clone_integral_markov_comp {S P : Type} [MeasurableSpace S] [MeasurableSpace P]
    (μ : Measure S) [IsProbabilityMeasure μ] (κ : Kernel S P) [IsMarkovKernel κ]
    {f : P→ℝ} (hf : Tame f) :
    (∫ p,f p ∂(κ ∘ₘ μ)) = ∫ s,∫ p,f p ∂κ s ∂μ := by
  let ff : S×P→ℝ := f ∘ Prod.snd
  have hi : Integrable ff (μ ⊗ₘ κ) := tame_int (pair_tame (f:=f) (r:=Prod.snd) hf measurable_snd)
  rw [← Measure.snd_compProd,Measure.snd,integral_map measurable_snd.aemeasurable
    hf.1.aestronglyMeasurable]
  exact Measure.integral_compProd hi

def cloneStaticProjection {β : ℝ} (hβ : 0<β) (D : Kern) : Kern :=
  inner ℝ (probeMark hβ 0) D • probeMark hβ 0

theorem clone_static_projection_cont {β : ℝ} (hβ : 0<β) : Continuous (cloneStaticProjection hβ) := by
  unfold cloneStaticProjection
  have he : Continuous (fun D : Kern=>inner ℝ (probeMark hβ 0) D) :=
    (continuous_const : Continuous (fun _ : Kern=>probeMark hβ 0)).inner
      (continuous_id : Continuous (id : Kern→Kern))
  exact he.smul (continuous_const : Continuous (fun _ : Kern=>probeMark hβ 0))

theorem clone_nonstatic_norm_actual {n : ℕ} {β : ℝ} (hβ : 0<β) (p q : History n) :
    ‖Rblock β p q-cloneStaticProjection hβ (Rblock β p q)‖^2 = nonstaticSq β (p,q) := by
  have hc : inner ℝ (Rblock β p q) (probeMark hβ 0) = staticCoord β (p,q) :=
    (real_inner_comm _ _).trans (static_project hβ p q)
  rw [norm_sub_sq_real,cloneStaticProjection,real_inner_smul_right,hc,
    static_project hβ,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,static_length,mul_one]
  rw [nonstaticSq,var_expand clock2 (f:=crossQ β p q) (tame_row (two_clock_tame β n) (p,q)),
    ← cross_norm]
  unfold staticCoord
  ring

def cloneStaticWitness {β : ℝ} (hβ : 0<β) (j k : ℕ) : CloneRetained→ᵇℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x=>min 1 (‖x.1 (j,k)-cloneStaticProjection hβ (x.1 (j,k))‖^2))
    (by
      have h : Continuous (fun x : CloneRetained=>x.1 (j,k)) := (continuous_apply _).comp continuous_fst
      exact continuous_const.min ((h.sub ((clone_static_projection_cont hβ).comp h)).norm.pow 2))
    1 (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (sq_nonneg _))];exact min_le_left ..)

theorem clone_static_witness_actual {n : ℕ} {β : ℝ} (hβ : 0<β) (i : Fin n) (j k : ℕ)
    (p : ℕ→History n) :
    cloneStaticWitness hβ j k (cloneRetainedActual β i p) = nonstaticSq β (p j,p k) := by
  change min 1 (‖Rblock β (p j) (p k)-cloneStaticProjection hβ (Rblock β (p j) (p k))‖^2) = _
  rw [clone_nonstatic_norm_actual hβ,min_eq_right (nonstatic_unit β _)]

theorem clone_retained_unmarked_pair_ltwo {n : ℕ} {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (i : Fin n) {j k : ℕ} (hj : j≠k) :
    (∫ x,cloneStaticWitness hβ j k x ∂
      (cloneRetainedLaw hΓ hβ 0 0 i : Measure CloneRetained)) ≤ 2*Γ*β/(3*(n:ℝ)) := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hΓ hβ 0 0
  change (∫ x,cloneStaticWitness hβ j k x ∂((κ ∘ₘ disorder n).map (cloneRetainedActual β i))) ≤ _
  rw [integral_map (clone_retained_actual_meas β i).aemeasurable
    (cloneStaticWitness hβ j k).continuous.measurable.aestronglyMeasurable]
  have ht : Tame (fun p : ℕ→History n=>nonstaticSq β (p j,p k)) :=
    pair_tame (nonstatic_tame β n) ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  simp_rw [clone_static_witness_actual]
  rw [clone_integral_markov_comp (disorder n) κ ht]
  have hInt : Integrable (fun g=>∫ p,nonstaticSq β (p j,p k) ∂κ g) (disorder n) := by
    refine Integrable.of_bound ((ht.1.stronglyMeasurable.integral_kernel (κ:=κ)).aestronglyMeasurable) 1 ?_
    filter_upwards with g
    have : IsProbabilityMeasure (κ g) := inferInstance
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun p=>nonstatic_nonneg β (p j,p k)))]
    exact (integral_mono (tame_int ht) (integrable_const 1)
      (fun p=>nonstatic_unit β (p j,p k))).trans_eq (by simp)
  refine (integral_mono hInt (integrable_const (2*Γ*β/(3*(n:ℝ)))) (fun g=>?_)).trans_eq (by simp)
  have hP : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β 0 0 g) :=
    fun _=>clone_panel_marked_probability hΓ hβ 0 0 g
  have e := @Measure.infinitePi_map_eval_prod ℕ (fun _=>History n) _
    (fun _=>clonePanelMarked Γ β 0 0 g) hP j k hj
  change (∫ p,nonstaticSq β (p j,p k) ∂cloneOriginalInfinite Γ β 0 0 g)≤_
  have he : (cloneOriginalInfinite Γ β 0 0 g).map (fun p=> (p j,p k)) =
      (gibbsLoops (energy g) Γ β).prod (gibbsLoops (energy g) Γ β) := by
    unfold cloneOriginalInfinite
    rw [e,clone_marked_zero_exact hΓ hβ g]
  rw [← integral_map ((measurable_pi_apply j).prodMk (measurable_pi_apply k)).aemeasurable
    (nonstatic_tame β n).1.aestronglyMeasurable,he]
  exact two_replica_l2 (Fin.pos i) (energy g) hΓ hβ

/-- Every off-diagonal of one actual common retained unmarked law
is the constant time-mean block, simultaneously almost surely.
This is the true unmarked same-disorder law, not a selected trial array. -/
theorem clone_retained_original_static {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ m,Fin (N m))
    (ρ : ProbabilityMeasure CloneRetained)
    (hρ : Tendsto (fun m=>cloneRetainedLaw hΓ hβ 0 0 (i m)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ j k : ℕ,j≠k →
      x.1 (j,k)=cloneStaticProjection hβ (x.1 (j,k)) := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro k
  by_cases hj : j=k
  · exact ae_of_all _ (fun x h=>(h hj).elim)
  let f := cloneStaticWitness hβ j k
  have hn (x : CloneRetained) : 0≤f x := le_min zero_le_one (sq_nonneg _)
  have h0 : Tendsto (fun m=>2*Γ*β/(3*(N m:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<3) ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN))
  have hS : Tendsto (fun m=>∫ x,f x ∂(cloneRetainedLaw hΓ hβ 0 0 (i m) : Measure CloneRetained))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _=>integral_nonneg hn) (fun m=>clone_retained_unmarked_pair_ltwo hΓ hβ (i m) hj)
  have hL := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ) f
  have hI : (∫ x,f x ∂(ρ : Measure CloneRetained))=0 := tendsto_nhds_unique hL hS
  have he := (integral_eq_zero_iff_of_nonneg hn (BoundedContinuousFunction.integrable (ρ : Measure CloneRetained) f)).mp hI
  filter_upwards [he] with x hx _
  have hz : min 1 (‖x.1 (j,k)-cloneStaticProjection hβ (x.1 (j,k))‖^2)=0 := hx
  have hnorm : ‖x.1 (j,k)-cloneStaticProjection hβ (x.1 (j,k))‖=0 := by
    by_contra nh
    exact (lt_min zero_lt_one (sq_pos_of_ne_zero nh)).ne' hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end SK
end
end
#print axioms SK.clone_integral_markov_comp
#print axioms SK.clone_nonstatic_norm_actual
#print axioms SK.clone_retained_unmarked_pair_ltwo
#print axioms SK.clone_retained_original_static
