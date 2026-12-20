module

public import SKArticleLeftAttachedRealization
public import SKTGlobalBound
public import SKFReprice
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory Set Finset
open scoped ENNReal NNReal
namespace SK

/-- Heat-tower stability for all changed cell masses, with a possibly
different terminal mark. The error is a sum, not the maximum, of
the exact budgeted cell errors. -/
theorem left_support_tower_lip {C B s E : ℝ} {F G : ℝ→ℝ} {w v : ℕ→ℝ}
    (h : controlledLog C F) (g : controlledLog B G) (j : unitSlope F)
    (hw : inMass w) (hv : inMass v) (he : ∀ x, |F x-G x|≤E) (l : ℕ) (x : ℝ) :
    |heatTower w (fun _=>s) l F x-heatTower v (fun _=>s) l G x|
      ≤ E+∑ i ∈ Finset.range l,cellBudget s*|w i-v i| := by
  induction l generalizing C B F G E with
  | zero =>
      change |F x-G x|≤E+∑ i ∈ Finset.range 0,cellBudget s*|w i-v i|
      simpa only [range_zero,sum_empty,add_zero] using he x
  | succ l ih =>
      have hs (y : ℝ) : |massStep (w l) s F y-massStep (v l) s G y|
          ≤ E+cellBudget s*|w l-v l| := by
        have m := cell_budget h j (hv l) (hw l) s y
        have fg := step_shift_order h g (s:=s) (x:=y) (y:=y)
          (hv l).1 le_rfl (E:=E) (fun z=>by linarith only [(abs_le.mp (he (y+s*z))).2])
        have gf := step_shift_order g h (s:=s) (x:=y) (y:=y)
          (hv l).1 le_rfl (E:=E) (fun z=>by linarith only [(abs_le.mp (he (y+s*z))).1])
        have ss := abs_sub_le (massStep (w l) s F y) (massStep (v l) s F y) (massStep (v l) s G y)
        have ll : |massStep (v l) s F y-massStep (v l) s G y|≤E :=
          abs_le.mpr ⟨by linarith only [gf],by linarith only [fg]⟩
        linarith only [m,ss,ll]
      have hh := ih (heat_step_bound h s (hw l).1) (heat_step_bound g s (hv l).1)
        (heat_unit h j (hw l).1 s) hs
      rw [sum_range_succ]
      change |heatTower w (fun _=>s) l (massStep (w l) s F) x-
        heatTower v (fun _=>s) l (massStep (v l) s G) x|≤_
      linarith only [hh]

/-- A continuous cutoff just above the hard clock boundary. It is
sandwiched by consecutive hard-clock indicators for every u, including
atoms exactly on a grid boundary. -/
def leftSupportRamp (k i : ℕ) (u : ↥Band) : ℝ :=
  max 0 (min 1 ((i:ℝ)+2-((k:ℝ)+1)*u.val))

theorem left_support_ramp_sandwich (k i : ℕ) (u : ↥Band) :
    directionCell k i u≤leftSupportRamp k i u ∧
    leftSupportRamp k i u≤directionCell k (i+1) u := by
  have k0 : 0<(k:ℝ)+1 := by positivity
  unfold directionCell leftSupportRamp
  constructor
  · split_ifs with hi
    · have e : u.val*((k:ℝ)+1)<(i:ℝ)+1 := by
        unfold level at hi
        push_cast at hi
        exact (lt_div_iff₀ k0).mp hi
      have v : (1:ℝ)≤(i:ℝ)+2-((k:ℝ)+1)*u.val := by linarith
      rw [min_eq_left v,max_eq_right zero_le_one]
    · exact le_max_left _ _
  · split_ifs with hi
    · exact max_le zero_le_one (min_le_left _ _)
    · have e : (i:ℝ)+2≤u.val*((k:ℝ)+1) := by
        have p := le_of_not_gt hi
        unfold level at p
        push_cast at p
        have q := (div_le_iff₀ k0).mp p
        linarith
      exact max_le le_rfl ((min_le_right _ _).trans (by linarith))

def leftSupportSmoothSlab (p : ProbabilityMeasure (↥Band)) (k i : ℕ) : ℝ :=
  ∫ u,leftSupportRamp k i u ∂p.toMeasure

theorem left_support_smooth_slab_sandwich (p : ProbabilityMeasure (↥Band)) (k i : ℕ) :
    slabMass p.toMeasure k i≤leftSupportSmoothSlab p k i ∧
      leftSupportSmoothSlab p k i≤slabMass p.toMeasure k (i+1) := by
  have c : Continuous (leftSupportRamp k i) := by
    unfold leftSupportRamp
    fun_prop
  have h : Integrable (leftSupportRamp k i) p.toMeasure := compact_int p.toMeasure c
  rw [← (direction_integral (α:=p.toMeasure) k i).2,
    ← (direction_integral (α:=p.toMeasure) k (i+1)).2]
  exact ⟨integral_mono (direction_integral k i).1 h (fun u=>(left_support_ramp_sandwich k i u).1),
    integral_mono h (direction_integral k (i+1)).1 (fun u=>(left_support_ramp_sandwich k i u).2)⟩

theorem left_support_smooth_slab_cont (k i : ℕ) :
    Continuous (fun p : ProbabilityMeasure (↥Band)=>leftSupportSmoothSlab p k i) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨leftSupportRamp k i,by unfold leftSupportRamp; fun_prop⟩ : C(↥Band,ℝ))

theorem left_support_smooth_tower_error {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X : Kern) (p : ProbabilityMeasure (↥Band)) (k : ℕ) :
    |heatTower (leftSupportSmoothSlab p k) (treeSite β k) (k+1)
        (terminalLog Γ β X 1) 0-continuumNum Γ β X p.toMeasure|
    ≤ 2*heatModulus (β/Real.sqrt ((k:ℝ)+1))+cellBudget (β/Real.sqrt ((k:ℝ)+1)) := by
  let s := β/Real.sqrt ((k:ℝ)+1)
  let F := terminalLog Γ β X 1
  let u := slabMass p.toMeasure k
  let v := leftSupportSmoothSlab p k
  have hu : inMass u := slab_unit k
  have hv (i : ℕ) : v i∈Set.Icc (0:ℝ) 1 :=
    ⟨(hu i).1.trans (left_support_smooth_slab_sandwich p k i).1,
      (left_support_smooth_slab_sandwich p k i).2.trans (hu (i+1)).2⟩
  have e (i : ℕ) : |v i-u i|≤u (i+1)-u i := by
    have h := left_support_smooth_slab_sandwich p k i
    change u i≤v i ∧ v i≤u (i+1) at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact sub_le_sub_right h.2 _
  have j := left_support_tower_lip (terminal_controlled hg hb X) (terminal_controlled hg hb X)
    (terminal_unit hg hb X 1) hv hu (E:=0) (fun _=>by simp) (k+1) 0 (s:=s)
  simp only [zero_add,← mul_sum] at j
  have sumtel : (∑ i ∈ range (k+1),(u (i+1)-u i))=u (k+1)-u 0 := Finset.sum_range_sub u (k+1)
  have hsum : (∑ i ∈ range (k+1),|v i-u i|)≤1 :=
    (sum_le_sum fun i _=>e i).trans (by rw [sumtel]; linarith only [(hu (k+1)).2,(hu 0).1])
  have j' := j.trans (mul_le_mul_of_nonneg_left hsum (cell_budget_nonneg s))
  rw [mul_one] at j'
  have b := continuum_bounds (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
    β p.toMeasure 0 k
  change continuumNum Γ β X p.toMeasure≤heatTower u (treeSite β k) (k+1) F 0 ∧
    heatTower u (treeSite β k) (k+1) F 0≤continuumNum Γ β X p.toMeasure+2*heatModulus s at b
  have ee : |heatTower u (treeSite β k) (k+1) F 0-continuumNum Γ β X p.toMeasure|
      ≤2*heatModulus s := by rw [abs_of_nonneg (sub_nonneg.mpr b.1)]; linarith only [b.2]
  apply (abs_sub_le _ (heatTower u (treeSite β k) (k+1) F 0) _).trans
  change |heatTower v (treeSite β k) (k+1) F 0-heatTower u (treeSite β k) (k+1) F 0|
    ≤cellBudget s at j'
  exact (add_le_add j' ee).trans_eq (add_comm _ _)

/-- Weak scalar-law and strong mark continuity of the actual continuum price.
No continuity at individual discontinuous hard CDF cells is assumed. -/
theorem original_left_continuum_price_tendsto {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {X : ℕ→Kern} {Y : Kern} (hx : Tendsto X atTop (𝓝 Y))
    {p : ℕ→ProbabilityMeasure (↥Band)} {a : ProbabilityMeasure (↥Band)}
    (hp : Tendsto p atTop (𝓝 a)) :
    Tendsto (fun n=>continuumPrice Γ β (X n) (p n).toMeasure) atTop
      (𝓝 (continuumPrice Γ β Y a.toMeasure)) := by
  have hnum : Tendsto (fun n=>continuumNum Γ β (X n) (p n).toMeasure) atTop
      (𝓝 (continuumNum Γ β Y a.toMeasure)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh : Tendsto (fun k : ℕ=>cellBudget β/((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hm := (modulus_vanish β).add hh
    rw [zero_add] at hm
    obtain ⟨k,hk⟩ := (hm.eventually (gt_mem_nhds (show 0<ε/3 by positivity))).exists
    let s := β/Real.sqrt ((k:ℝ)+1)
    have hB : cellBudget s≤cellBudget β/((k:ℝ)+1) := by
      apply (le_div_iff₀ (by positivity : 0<(k:ℝ)+1)).mpr
      have a0 := mesh_budget_uniform β k
      push_cast at a0
      simpa only [s,mul_comm] using a0
    have hErr : 2*heatModulus s+cellBudget s<ε/3 := by
      change 2*heatModulus s+cellBudget β/((k:ℝ)+1)<ε/3 at hk
      linarith only [hk,hB]
    have normt := (hx.sub (tendsto_const_nhds (x:=Y))).norm
    rw [sub_self,norm_zero] at normt
    have sums : Tendsto (fun n=> ∑ i ∈ range (k+1),cellBudget s*
        |leftSupportSmoothSlab (p n) k i-leftSupportSmoothSlab a k i|) atTop (𝓝 0) := by
      have v (i : ℕ) := (left_support_smooth_slab_cont k i).tendsto a |>.comp hp
      have vv (i : ℕ) : Tendsto (fun n=>cellBudget s*
          |leftSupportSmoothSlab (p n) k i-leftSupportSmoothSlab a k i|) atTop (𝓝 0) := by
        simpa only [Function.comp_apply,sub_self,abs_zero,mul_zero] using ((v i).sub (tendsto_const_nhds (x:=leftSupportSmoothSlab a k i))).abs.const_mul (cellBudget s)
      simpa only [sum_const_zero] using tendsto_finsetSum (range (k+1)) (fun i _=>vv i)
    have zz := normt.add sums
    rw [zero_add] at zz
    filter_upwards [zz.eventually (gt_mem_nhds (show 0<ε/3 by positivity))] with n hn
    rw [Real.dist_eq]
    let F := fun q Z=>heatTower (leftSupportSmoothSlab q k) (treeSite β k) (k+1)
      (terminalLog Γ β Z 1) 0
    have d1 := left_support_smooth_tower_error hg hb (X n) (p n) k
    have d2 := left_support_smooth_tower_error hg hb Y a k
    have inS (b : ProbabilityMeasure (↥Band)) (i : ℕ) : leftSupportSmoothSlab b k i∈Set.Icc (0:ℝ) 1 :=
      ⟨((slab_unit (α:=b.toMeasure) k i).1).trans (left_support_smooth_slab_sandwich b k i).1,
       (left_support_smooth_slab_sandwich b k i).2.trans (slab_unit (α:=b.toMeasure) k (i+1)).2⟩
    have d12 := left_support_tower_lip (terminal_controlled hg hb (X n))
      (terminal_controlled hg hb Y) (terminal_unit hg hb (X n) 1) (inS (p n)) (inS a)
      (terminal_diff_bound hg hb Y (X n) 1) (k+1) 0 (s:=s)
    change |F (p n) (X n)-F a Y|≤_ at d12
    change |F (p n) (X n)-continuumNum Γ β (X n) (p n).toMeasure|≤
      2*heatModulus s+cellBudget s at d1
    change |F a Y-continuumNum Γ β Y a.toMeasure|≤2*heatModulus s+cellBudget s at d2
    have f1 := abs_sub_le (continuumNum Γ β (X n) (p n).toMeasure)
      (F (p n) (X n)) (continuumNum Γ β Y a.toMeasure)
    have f2 := abs_sub_le (F (p n) (X n)) (F a Y) (continuumNum Γ β Y a.toMeasure)
    rw [abs_sub_comm (continuumNum Γ β (X n) (p n).toMeasure) (F (p n) (X n))] at f1
    linarith only [d1,d2,d12,f1,f2,hErr,hn]
  have hsq : Continuous (fun a : ProbabilityMeasure (↥Band)=>∫ u,u.val^2 ∂a.toMeasure) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun u=>u.val^2,by fun_prop⟩ : C(↥Band,ℝ))
  exact hnum.add ((((hsq.tendsto a).comp hp).const_mul (β^2/4)))

end SK

#print axioms SK.left_support_tower_lip
#print axioms SK.left_support_ramp_sandwich
#print axioms SK.left_support_smooth_slab_sandwich
#print axioms SK.left_support_smooth_tower_error
#print axioms SK.original_left_continuum_price_tendsto

