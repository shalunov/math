module

public import SKArticleLeftAttachedRealization
public import SKCloneCanonicalLag
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory Marked SKCold.Winding
open scoped ENNReal NNReal RealInnerProductSpace
namespace SK
open ScalarCascade

theorem gridGood_of_tendsto_retained {Γ β : ℝ} {hb : 0<β}
    {w : ℕ→GridSpace β} {u : GridSpace β} (hw : Tendsto w atTop (𝓝 u))
    (good : ∀ n,GridGood Γ hb (w n)) : GridGood Γ hb u := by
  have lim (a b : Tick β) : Tendsto (fun n=>readQ (w n) a b) atTop (𝓝 (readQ u a b)) :=
    ((read_cont a b).tendsto u).comp hw
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b
    exact tendsto_nhds_unique ((lim a b).congr fun n=>(good n).sym a b) (lim b a)
  · intro a
    exact tendsto_nhds_unique ((lim a a).congr fun n=>(good n).diag a) tendsto_const_nhds
  · intro b
    exact tendsto_nhds_unique ((lim (lastTick hb) b).congr fun n=>(good n).seam b) (lim (origin hb) b)
  · intro a b v
    exact le_of_tendsto ((lim a v).sub (lim b v)).abs (.of_forall fun n=>(good n).lip a b v)
  · intro a b d hd he hf
    exact tendsto_nhds_unique ((lim a b).congr fun n=>(good n).lag a b d hd he hf) (lim (origin hb) d)

theorem original_profile_tendsto_of_gridGood {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {w : ℕ→GridSpace β} {u : GridSpace β} (hw : Tendsto w atTop (𝓝 u))
    (good : ∀ n,GridGood Γ hb (w n)) {t : ℝ} (ht : t∈Icc 0 β) :
    Tendsto (fun n=>profile Γ hb (w n) t) atTop (𝓝 (profile Γ hb u t)) := by
  have gu := gridGood_of_tendsto_retained hw good
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(6*(Γ+1))
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨i,hi⟩ := ((lower_tendsto hb ht).eventually (Metric.ball_mem_nhds _ hd)).exists
  let a := lowerTick hb i t
  have da : |t-a.val|<d := by
    simpa only [Metric.mem_ball,Real.dist_eq,abs_sub_comm] using hi
  have sm : 2*Γ*|t-a.val|<ε/3 := by
    have h : 0<6*(Γ+1) := by positivity
    have u := (lt_div_iff₀ h).mp da
    nlinarith only [u,abs_nonneg (t-a.val)]
  have lim : Tendsto (fun n=>profile Γ hb (w n) a.val) atTop (𝓝 (profile Γ hb u a.val)) := by
    simp only [fun n=>profile_tick hg (good n) a,profile_tick hg gu a]
    exact ((read_cont (origin hb) a).tendsto u).comp hw
  filter_upwards [lim.eventually (Metric.ball_mem_nhds _ (show 0<ε/3 by positivity))] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := (profile_lip hg hb (w n) t a.val).trans_lt sm
  have h2 := (profile_lip hg hb u a.val t).trans_lt (by simpa [abs_sub_comm] using sm)
  have e := abs_sub_le (profile Γ hb (w n) t) (profile Γ hb (w n) a.val) (profile Γ hb u t)
  have e' := abs_sub_le (profile Γ hb (w n) a.val) (profile Γ hb u a.val) (profile Γ hb u t)
  linarith only [h1,h2,hn,e,e']

/-- Exact stationary dyad at a strong limit of sampled original blocks,
not just convergence of averaged squared lengths. -/
theorem original_dyad_of_strong_retained {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {w : ℕ→GridSpace β} {u : GridSpace β} (hw : Tendsto w atTop (𝓝 u))
    {D : ℕ→Kern} {C : Kern} (hD : Tendsto D atTop (𝓝 C))
    (gd : ∀ n,GridGood Γ hb (w n))
    (eq : ∀ n,unitProfile Γ hb (w n)=ᵐ[clock2] D n) :
    unitProfile Γ hb u =ᵐ[clock2] C := by
  obtain ⟨φ,hφ,lim⟩ := (tendstoInMeasure_of_tendsto_Lp hD).exists_seq_tendsto_ae
  have pp : ∀ᵐ y ∂clock2,y.1∈Ioc (0:ℝ) 1 ∧ y.2∈Ioc (0:ℝ) 1 := by
    have a : ∀ᵐ y ∂clock,y∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae a)
  filter_upwards [ae_all_iff.mpr eq,lim,pp] with y hh hy yy
  have t0 : |β*y.1-β*y.2|∈Icc 0 β := by
    refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩⟩ <;>
      nlinarith only [mul_pos hb yy.1.1,mul_pos hb yy.2.1,
        mul_le_mul_of_nonneg_left yy.1.2 hb.le,mul_le_mul_of_nonneg_left yy.2.2 hb.le]
  have ll := (original_profile_tendsto_of_gridGood hg hb hw gd t0).comp hφ.tendsto_atTop
  have a : Tendsto (fun n=>unitProfile Γ hb (w (φ n)) y) atTop
      (𝓝 (unitProfile Γ hb u y)) := ll
  exact tendsto_nhds_unique (a.congr fun n=>hh (φ n)) hy

theorem original_hankel_sub_of_retained_limits {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {w : ℕ→GridSpace β} {u : GridSpace β} (hw : Tendsto w atTop (𝓝 u))
    (gd : ∀ n,GridGood Γ hb (w n)) {q : ℕ→ℝ} {r : ℝ} (hq : Tendsto q atTop (𝓝 r))
    (hre : ∀ n,HankelPositive β (fun t=>profile Γ hb (w n) t-q n)) :
    HankelPositive β (fun t=>profile Γ hb u t-r) := by
  intro m v b hv
  have hl (i j : Fin m) : Tendsto (fun n=>profile Γ hb (w n) (v i+v j)-q n) atTop
      (𝓝 (profile Γ hb u (v i+v j)-r)) := by
    have hi : v i+v j∈Icc 0 β :=
      ⟨add_nonneg (hv i).1 (hv j).1,by linarith only [(hv i).2,(hv j).2]⟩
    exact (original_profile_tendsto_of_gridGood hg hb hw gd hi).sub hq
  unfold hankel
  apply ge_of_tendsto (tendsto_finsetSum _ fun i _=>
    tendsto_finsetSum _ fun j _=>(hl i j).const_mul (b i*b j))
  exact .of_forall fun n=>hre n m v b hv

/-- An AE property can be sampled near every point in the strong support
of its continuous image. This uses the actual supplied law and not a
new choice of thermodynamic subsequence. -/
theorem original_strong_support_approximants {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [PseudoMetricSpace B] [OpensMeasurableSpace B]
    {μ : Measure A} {f : A→B} (hf : Measurable f) {P : A→Prop}
    (hp : ∀ᵐ a ∂μ,P a) {x : B} (hx : x∈(μ.map f).support) :
    ∃ a : ℕ→A,(∀ n,P (a n)) ∧ Tendsto (fun n=>f (a n)) atTop (𝓝 x) := by
  have exists_ball (n : ℕ) : ∃ a,P a ∧ f a∈Metric.ball x (1/((n:ℝ)+1)) := by
    let U := Metric.ball x (1/((n:ℝ)+1))
    have ms : MeasurableSet U := Metric.isOpen_ball.measurableSet
    have pos := (Measure.mem_support_iff_forall x).mp hx U
      (Metric.ball_mem_nhds _ (by positivity))
    rw [Measure.map_apply hf ms] at pos
    by_contra! hz
    have e : μ (f ⁻¹' U)=0 := measure_mono_null
      (show f ⁻¹' U⊆{a | ¬ P a} from fun a ha hP=>hz a hP ha) (ae_iff.mp hp)
    exact pos.ne' e
  choose a ap ab using exists_ball
  refine ⟨a,ap,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  exact (show dist (f (a n)) x<1/((n:ℝ)+1) from ab n).trans hn

end SK

#print axioms SK.gridGood_of_tendsto_retained
#print axioms SK.original_profile_tendsto_of_gridGood
#print axioms SK.original_dyad_of_strong_retained
#print axioms SK.original_hankel_sub_of_retained_limits
#print axioms SK.original_strong_support_approximants

