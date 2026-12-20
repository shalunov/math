module
public import SlowConstruction


/-! Power -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}

def mixM6 (m w t : ℝ) := |t| ^ m * (w/2 * free w t)

theorem mixBound6 {w m : ℝ} (h : 0 < w) (b : 0 ≤ m)
    (i : Integrable (mixM6 m w)) : (1/w)^m ≤ (2/Real.exp (-2)) * ∫ t, mixM6 m w t := by
  let c := (1/w)^m * (w/2 * Real.exp (-2))
  have l : 1/w ≤ 2/w := by gcongr;norm_num
  have a : (∫ _t in Set.Ioc (1/w) (2/w), c) ≤ ∫ t, mixM6 m w t := by
    apply le_trans _ (setIntegral_le_integral (s:=Set.Ioc (1/w) (2/w)) i (ae_of_all _ fun t => by unfold mixM6 free;positivity))
    apply integral_mono_ae (integrableOn_const (by simp) : IntegrableOn (fun _ => c)
      (Set.Ioc (1/w) (2/w)) volume) i.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t x
    have p := x.1
    have j := (le_div_iff₀ h).mp x.2
    have y : 0 < t := (by positivity : 0 < 1/w).trans p
    unfold c mixM6 free
    rw [abs_of_pos y]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) p.le b) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (by positivity) (by positivity)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le l,smul_eq_mul] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2/Real.exp (-2)))
  unfold c
  apply le_of_eq
  field_simp;ring

theorem inverseM6 [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w) (b : 0 ≤ s)
    (i : HasMoment s (proper σ)) :
    Integrable (fun w => (1/w)^s) σ ∧
    (∫ w, (1/w)^s ∂σ) ≤ (2/Real.exp (-2))*moment s (proper σ) := by
  have h : Integrable (Function.uncurry (fun w t : ℝ => w/2*free w t)) (σ.prod volume) := by
    apply (integrable_prod_iff (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry free; fun_prop))).mpr
    constructor
    · filter_upwards [p] with w hw
      exact (free_integral _ hw).1.const_mul (w/2)
    · apply (integrable_const (1:ℝ)).congr
      filter_upwards [p] with w hw
      change 1 = ∫ t, ‖w/2*free w t‖
      have l (t : ℝ) : 0 ≤ w/2*free w t := by unfold free; positivity
      simp_rw [Real.norm_of_nonneg (l _),integral_const_mul,(free_integral w hw).2]
      field_simp
  rw [HasMoment,proper,dm_integrable proper_meas (proper_nn p)] at i
  have j : Integrable (Function.uncurry (mixM6 s)) (σ.prod volume) := by
    refine (integrable_prod_iff' (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry mixM6 free;fun_prop))).mpr ⟨?_,i.congr ?_⟩
    · filter_upwards [h.prod_left_ae] with t a
      exact a.const_mul (|t|^s)
    filter_upwards with t
    rw [properLine,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [p] with w hw
    exact (Real.norm_of_nonneg (by unfold free;positivity : 0 ≤ |t|^s * (w/2*free w t))).symm
  have e := j.integral_prod_left.const_mul (2/Real.exp (-2))
  have v : ∀ᵐ w ∂σ, (1/w)^s ≤ (2/Real.exp (-2)) * ∫ t, mixM6 s w t := by
    filter_upwards [p,j.prod_right_ae] with w a q;exact mixBound6 a b q
  have f : Integrable (fun w => (1/w)^s) σ := by
    refine e.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [v,p] with w l a;rw [Real.norm_of_nonneg (by positivity)];exact l
  refine ⟨f,(integral_mono_ae f e v).trans_eq ?_⟩
  simp only [Function.uncurry]
  rw [integral_const_mul,integral_integral_swap j,moment,proper,dm_int proper_meas (proper_nn p)]
  simp only [properLine,mixM6,integral_const_mul]

end Marked
end
end

/-! T -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}

def T6 (σ : Measure ℝ) := ∫ w, 1/w^2 ∂σ

theorem invT6 [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w) (i : HasMoment 2 (proper σ)) :
    Integrable (fun w => 1/w^2) σ :=
  by simpa only [Real.rpow_two,div_pow,one_pow] using (inverseM6 p (by norm_num) i).1

theorem diffT6 [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w) (i : HasMoment 2 (proper σ)) :
    T6 σ = half (proper σ) := by
  have j := invT6 p i
  have d (s) : ∀ᵐ w ∂σ, ‖1/(w^2+s^2)‖ ≤ 1/w^2 := by
    filter_upwards [p] with w h
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have a (s) : Integrable (fun w => 1/(w^2+s^2)) σ :=
    j.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (d _)
  have l : Tendsto (fun s => ∫ w, 1/(w^2+s^2) ∂σ) (𝓝[>] 0) (𝓝 (T6 σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => (a s).aestronglyMeasurable) (Eventually.of_forall d) j ?_
    filter_upwards [p] with w h
    have u : ContinuousAt (fun s : ℝ => 1/(w^2+s^2)) 0 := by fun_prop (disch:=positivity)
    simpa using (u.continuousWithinAt (s:=Ioi 0)).tendsto
  have := (proper_data p).1
  apply tendsto_nhds_unique l
  apply (dec_limit i).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have it : Integrable (fun w => w^2/(w^2+s^2)) σ := by
    apply ((integrable_const (1:ℝ)).sub ((a s).const_mul (s^2))).congr
    filter_upwards [p] with w h
    change 1-s^2*(1/(w^2+s^2)) = _
    field_simp;ring
  rw [dec,(proper_data p).2.2,properMass6 p,mass,stieltjes,
    ←integral_sub (integrable_const _) it,←integral_div]
  apply integral_congr_ae
  filter_upwards [p] with w h; field_simp; ring

theorem sqInv6 [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w) (i : HasMoment 2 (proper σ)) :
    Integrable (fun y => 1/y^2) (squareLaw σ) ∧ (∫ y, 1/y^2 ∂squareLaw σ) = half (proper σ) := by
  rw [squareInt _ (by fun_prop),squareTest _ (by fun_prop),←diffT6 p i]
  have e : (fun w : ℝ => w^2 • (1/(w^2)^2)) =ᵐ[σ] fun w => 1/w^2 := by
    filter_upwards [p] with w h;rw [smul_eq_mul];field_simp
  exact ⟨(invT6 p i).congr e.symm,integral_congr_ae e⟩

end Marked
end
end

/-! Nine -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}

theorem sqNine6 [IsFiniteMeasure σ] (p : ∀ᵐ w ∂σ, 0 < w) (i : HasMoment (5/2) (proper σ)) :
    Integrable (fun y => (1/y)^(9/4:ℝ)) (squareLaw σ) ∧
    (∫ y, (1/y)^(9/4:ℝ) ∂squareLaw σ) ≤ 2/Real.exp (-2)*moment (5/2) (proper σ) := by
  rw [squareInt _ (by fun_prop),squareTest _ (by fun_prop)]
  have e : (fun w : ℝ => w^2 • ((1/w^2)^(9/4:ℝ))) =ᵐ[σ] fun w => (1/w)^(5/2:ℝ) := by
    filter_upwards [p] with w h
    rw [smul_eq_mul,one_div,one_div,Real.inv_rpow (by positivity),Real.inv_rpow (by positivity),
      ←Real.rpow_natCast_mul h.le,show (↑(2:ℕ):ℝ)*(9/4) = 2+5/2 by norm_num,Real.rpow_add h,Real.rpow_two]
    have := Real.rpow_pos_of_pos h (5/2:ℝ)
    field_simp
  have v := inverseM6 p (by norm_num) i
  exact ⟨v.1.congr e.symm,(integral_congr_ae e).trans_le v.2⟩

end Marked
end
end


#check Marked.mixBound6
#print axioms Marked.mixBound6
#check Marked.inverseM6
#print axioms Marked.inverseM6
#check Marked.invT6
#print axioms Marked.invT6
#check Marked.diffT6
#print axioms Marked.diffT6
#check Marked.sqInv6
#print axioms Marked.sqInv6
#check Marked.sqNine6
#print axioms Marked.sqNine6
