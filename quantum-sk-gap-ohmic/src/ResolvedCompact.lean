module
public import ResolvedScale


/-! Compact -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

def swept6 (A : Set ℝ) (η w : ℝ) := ∫ x in A, poisson η w x
theorem sweptNN6 (A : Set ℝ) (p : 0 < η) (w : ℝ) : 0 ≤ swept6 A η w :=
  integral_nonneg (poisNN6 p w)

theorem sweptB6 (b : l ≤ L) (v : A ⊆ Set.Ioc l L) (p : 0 < η) (w : ℝ) :
    swept6 A η w ≤ Real.pi := by
  have q := (poisson_integral p w l L)
  rw [intervalIntegral.integral_of_le b] at q
  have i : IntegrableOn (poisson η w) (Set.Ioc l L) :=
    (poisson_cont p w).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (setIntegral_mono_set i (ae_of_all _ (poisNN6 p w)) (ae_of_all _ fun x hx => v hx)).trans ?_
  rw [q]
  linarith [Real.arctan_lt_pi_div_two ((L-w)/η),Real.neg_pi_div_two_lt_arctan ((l-w)/η)]

theorem sweptOutside6 (c : IsCompact A) {w : ℝ} (v : w ∉ A) :
    Tendsto (fun η => swept6 A η w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,h,u⟩ := Metric.isOpen_iff.mp c.isClosed.isOpen_compl w v
  have n : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have t := (n.div_const (r^2)).const_mul (volume.real A)
  rw [zero_div,mul_zero] at t
  apply squeeze_zero' _ _ t
  · filter_upwards [self_mem_nhdsWithin] with η p;exact sweptNN6 A p w
  filter_upwards [self_mem_nhdsWithin] with η p
  change 0 < η at p
  rw [←smul_eq_mul,←setIntegral_const]
  apply integral_mono_ae ((poisson_cont p w).continuousOn.integrableOn_compact c)
    (integrableOn_const c.measure_lt_top.ne)
  filter_upwards [ae_restrict_mem c.measurableSet] with x hx
  have d : r ≤ |x-w| := by
    rw [←Real.dist_eq]
    exact le_of_not_gt (fun j => u (Metric.mem_ball.mpr j) hx)
  change poisson η w x ≤ η/r^2
  apply div_le_div_of_nonneg_left p.le (sq_pos_of_pos h)
  nlinarith [pow_le_pow_left₀ h.le d 2, sq_abs (x-w),sq_nonneg η]

theorem sweepSwap6 (σ : Measure ℝ) [IsFiniteMeasure σ] (c : IsCompact A) (p : 0 < η) :
    Integrable (swept6 A η) σ ∧ (∫ x in A, blur6 σ η x) = ∫ w, swept6 A η w ∂σ := by
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ];exact c.measure_lt_top⟩
  have i : Integrable (Function.uncurry (poisson η)) (σ.prod (volume.restrict A)) :=
    (integrable_const (1/η)).mono' (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry poisson;fun_prop)) (ae_of_all _ fun x => poisB6 p x.1 x.2)
  exact ⟨i.integral_prod_left,(integral_integral_swap i).symm⟩

theorem sweptUpper6 (σ : Measure ℝ) [IsFiniteMeasure σ] (c : IsCompact A)
    (b : l ≤ L) (v : A ⊆ Set.Ioc l L) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), (∫ x in A, blur6 σ η x) ≤ Real.pi*σ.real A + δ := by
  have t : Tendsto (fun η => ∫ w in Aᶜ, swept6 A η w ∂σ) (𝓝[>] 0) (𝓝 0) := by
    suffices t : Tendsto (fun η => ∫ w in Aᶜ, swept6 A η w ∂σ) (𝓝[>] 0) (𝓝 (∫ _w in Aᶜ, (0:ℝ) ∂σ)) by simpa using t
    refine tendsto_integral_filter_of_dominated_convergence (μ:=σ.restrict Aᶜ) (F:=swept6 A) (f:=fun _ => (0:ℝ)) (fun _ => Real.pi) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with η h
      exact (sweepSwap6 σ c h).1.integrableOn.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η h
      filter_upwards with w
      rw [Real.norm_of_nonneg (sweptNN6 A h _)]
      exact sweptB6 b v h w
    exact (ae_restrict_mem c.measurableSet.compl).mono fun _ h => sweptOutside6 c h
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds d)] with η h y
  obtain ⟨i,e⟩ := sweepSwap6 σ c h
  rw [e,←integral_add_compl c.measurableSet i]
  apply add_le_add _ y.le
  rw [mul_comm,←smul_eq_mul,←setIntegral_const]
  exact integral_mono i.integrableOn (integrable_const _) (sweptB6 b v h)

end Marked
end
end

/-! Inner -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {μ σ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
  {η x r L l B : ℝ} {A : Set ℝ}

def short6 (B : ℝ) (f : ℝ → ℝ) (x : ℝ) := max (B/Real.pi*x-f x) 0
def cost6 (l L B : ℝ) (f : ℝ → ℝ) := ∫ x in Set.Ioc l L, short6 B f x

theorem shortNN6 (B : ℝ) (f : ℝ → ℝ) (x : ℝ) : 0 ≤ short6 B f x := le_max_right _ _
theorem costNN6 (l L B : ℝ) (f : ℝ → ℝ) : 0 ≤ cost6 l L B f := integral_nonneg (shortNN6 B f)
theorem lineInt6 (l L B : ℝ) : IntegrableOn (fun x => B/Real.pi*x) (Set.Ioc l L) :=
  (show Continuous (fun x : ℝ => B/Real.pi*x) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem shortI6 {f : ℝ → ℝ} (B : ℝ) (i : IntegrableOn f (Set.Ioc l L)) :
    IntegrableOn (short6 B f) (Set.Ioc l L) :=
  ((lineInt6 l L B).sub i).sup (integrable_const _)

theorem inner6 {f : ℝ → ℝ} (p : ∀ x, 0 ≤ f x) (b : IntegrableOn f A)
    (m : MeasurableSet A) {d : ℝ} (h : 0 < d) :
    ∃ C ⊆ A, IsCompact C ∧ (∫ x in A, f x) ≤ (∫ x in C, f x) + d := by
  let ρ := dm (A.indicator f)
  have i := (integrable_indicator_iff m).mpr b
  have : IsFiniteMeasure ρ := dm_finite i (fun x => Set.indicator_nonneg (fun t _ => p t) x)
  have e (C : Set ℝ) (v : MeasurableSet C) (u : C ⊆ A) : ρ.real C = ∫ x in C, f x := by
    unfold ρ dm
    rw [measureReal_def,withDensity_apply _ v,←ofReal_integral_eq_lintegral_ofReal i.integrableOn
      (ae_of_all _ fun x => Set.indicator_nonneg (fun t _ => p t) x),
      setIntegral_indicator m,inter_eq_left.mpr u, ENNReal.toReal_ofReal (integral_nonneg p)]
  obtain ⟨C,u,v,y⟩ := m.exists_isCompact_lt_add (μ:=ρ) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr h).ne'
  refine ⟨C,u,v,?_⟩
  rw [←e A m (Subset.refl _),←e C v.measurableSet u]
  have t := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) y.le
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h.le] at t
  exact t

theorem costInner6 {f : ℝ → ℝ} (m : Measurable f) (i : IntegrableOn f (Set.Ioc l L))
    {d : ℝ} (h : 0 < d) (B : ℝ) :
    ∃ C ⊆ Set.Ioc l L, IsCompact C ∧
    cost6 l L B f ≤ (∫ x in C, B/Real.pi*x) - (∫ x in C, f x) + d := by
  let A := {x | f x ≤ B/Real.pi*x}
  have v : MeasurableSet A := measurableSet_le m (by fun_prop)
  let D := Set.Ioc l L ∩ A
  have j := shortI6 B i
  have e : cost6 l L B f = ∫ x in D, short6 B f x := by
    rw [cost6,show D = Set.Ioc l L ∩ A from rfl,←setIntegral_indicator v]
    apply integral_congr_ae
    filter_upwards with x
    rw [Set.indicator_apply]
    split
    · rfl
    · next hx => exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))
  obtain ⟨C,a,b,t⟩ := inner6 (shortNN6 B f) (j.mono_set inter_subset_left)
    (measurableSet_Ioc.inter v) h
  have u := a.trans inter_subset_left
  refine ⟨C,u,b,e.trans_le (t.trans_eq ?_)⟩
  rw [←integral_sub ((lineInt6 _ _ _).mono_set u) (i.mono_set u)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem b.measurableSet] with x hx
  exact max_eq_left (sub_nonneg.mpr (a hx).2)

end Marked
end
end


#check Marked.sweptNN6
#print axioms Marked.sweptNN6
#check Marked.sweptB6
#print axioms Marked.sweptB6
#check Marked.sweptOutside6
#print axioms Marked.sweptOutside6
#check Marked.sweepSwap6
#print axioms Marked.sweepSwap6
#check Marked.sweptUpper6
#print axioms Marked.sweptUpper6
#check Marked.shortNN6
#print axioms Marked.shortNN6
#check Marked.costNN6
#print axioms Marked.costNN6
#check Marked.lineInt6
#print axioms Marked.lineInt6
#check Marked.shortI6
#print axioms Marked.shortI6
#check Marked.inner6
#print axioms Marked.inner6
#check Marked.costInner6
#print axioms Marked.costInner6
