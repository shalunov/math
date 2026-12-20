module
public import SKNativeColdLagBound
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical Topology Polynomial
namespace SK

private theorem compactP_polynomial_integrable (p : ℝ[X]) (ν : CompactP) :
    Integrable (fun x : CompactX=>p.eval x.val) (ν : Measure CompactX) :=
  (p.toContinuousMapOn (Icc (0:ℝ) 1)).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem compactP_integral_error (f g : C(CompactX,ℝ)) (ν : CompactP) :
    |(∫ x,f x ∂(ν : Measure CompactX))-(∫ x,g x ∂(ν : Measure CompactX))|≤‖f-g‖ := by
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := (ν : Measure CompactX))
    (HasCompactSupport.of_compactSpace _)
  have hg := g.continuous.integrable_of_hasCompactSupport (μ := (ν : Measure CompactX))
    (HasCompactSupport.of_compactSpace _)
  rw [←integral_sub hf hg,←Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le
    (integrable_const (μ:=(ν : Measure CompactX)) ‖f-g‖)
    (Eventually.of_forall fun x=>(f-g).norm_coe_le_norm x)
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,ContinuousMap.sub_apply] using hb

private theorem compactP_poly_limit {A : Type*} {l : Filter A} {u : A→CompactP} {ν : CompactP}
    (hm : ∀ k : ℕ, Tendsto (fun a=>∫ x : CompactX,x.val^k ∂(u a : Measure CompactX))
      l (𝓝 (∫ x : CompactX,x.val^k ∂(ν : Measure CompactX)))) (p : ℝ[X]) :
    Tendsto (fun a=>∫ x : CompactX,p.eval x.val ∂(u a : Measure CompactX))
      l (𝓝 (∫ x : CompactX,p.eval x.val ∂(ν : Measure CompactX))) := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    simpa only [Polynomial.eval_monomial,integral_const_mul] using (hm n).const_mul a
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    have h (v : CompactP) := integral_add (compactP_polynomial_integrable p v)
      (compactP_polynomial_integrable q v)
    simp_rw [h]
    exact hp.add hq

/-- On the actual compactification x=exp(-w), all nonnegative integer
Laplace tests plus the unit mass determine weak convergence. -/
theorem compactP_limit_of_monomials {A : Type*} {l : Filter A} {u : A→CompactP} {ν : CompactP}
    (hm : ∀ k : ℕ, Tendsto (fun a=>∫ x : CompactX,x.val^k ∂(u a : Measure CompactX))
      l (𝓝 (∫ x : CompactX,x.val^k ∂(ν : Measure CompactX)))) :
    Tendsto u l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let F : C(CompactX,ℝ) := ⟨f,f.continuous⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 F (ε/3) (by positivity)
  let X := p.toContinuousMapOn (Icc (0:ℝ) 1)
  have hP : Tendsto (fun a=>∫ x,X x ∂(u a : Measure CompactX)) l
      (𝓝 (∫ x,X x ∂(ν : Measure CompactX))) := compactP_poly_limit hm p
  filter_upwards [Metric.tendsto_nhds.mp hP (ε/3) (by positivity)] with a ha
  have h1 := (compactP_integral_error X F (u a)).trans_lt hp
  have h2 := (compactP_integral_error X F ν).trans_lt hp
  rw [Real.dist_eq] at ha ⊢
  change |(∫ x,F x ∂(u a : Measure CompactX))-(∫ x,F x ∂(ν : Measure CompactX))|<ε
  have ht : (∫ x,F x ∂(u a : Measure CompactX))-(∫ x,F x ∂(ν : Measure CompactX)) =
      -((∫ x,X x ∂(u a : Measure CompactX))-(∫ x,F x ∂(u a : Measure CompactX)))+
      ((∫ x,X x ∂(u a : Measure CompactX))-(∫ x,X x ∂(ν : Measure CompactX)))+
      ((∫ x,X x ∂(ν : Measure CompactX))-(∫ x,F x ∂(ν : Measure CompactX))) := by ring
  rw [ht]
  calc
    _ ≤ |- ((∫ x,X x ∂(u a : Measure CompactX))-(∫ x,F x ∂(u a : Measure CompactX)))|
      + |(∫ x,X x ∂(u a : Measure CompactX))-(∫ x,X x ∂(ν : Measure CompactX))|
      + |(∫ x,X x ∂(ν : Measure CompactX))-(∫ x,F x ∂(ν : Measure CompactX))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by rw [abs_neg]; linarith only [h1,h2,ha]

theorem compactP_power_eq_laplace {ν : SpectrumP} (h : NonnegFreq ν) (k : ℕ) :
    (∫ x : CompactX,x.val^k ∂(compactify 1 ν : Measure CompactX))=coldLaplaceLag ν k := by
  unfold compactify coldLaplaceLag
  rw [ProbabilityMeasure.toMeasure_map,integral_map (freqX_cont 1).measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : CompactX=>x.val^k) _)]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  have hx' : -(1:ℝ)*x≤0 := by linarith
  change Real.exp (min (-(1:ℝ)*x) 0)^k=_
  rw [min_eq_left hx',←Real.exp_nat_mul]
  congr 1
  ring

theorem compactP_has_finite_frequencies (ν : SpectrumP) :
    atFinite (compactify 1 ν) := by
  unfold atFinite compactify
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (freqX_cont 1).measurable.aemeasurable
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet).mpr
    (Eventually.of_forall fun x=>Real.exp_pos _)

/-- Source-preserving weak limit on actual nonnegative frequencies.
Only the ordinary cold limit of the finite-circle probability measures
is taken here; the size limit is already reflected in the input family. -/
theorem cold_weak_of_laplace {A : Type*} {l : Filter A} {u : A→SpectrumP} {ν : SpectrumP}
    (hu : ∀ᶠ a in l,NonnegFreq (u a)) (hν : NonnegFreq ν)
    (h : ∀ k : ℕ,Tendsto (fun a=>coldLaplaceLag (u a) k)
      l (𝓝 (coldLaplaceLag ν k))) :
    Tendsto u l (𝓝 ν) := by
  have hcomp : Tendsto (fun a=>compactify 1 (u a)) l (𝓝 (compactify 1 ν)) := by
    apply compactP_limit_of_monomials
    intro k
    rw [compactP_power_eq_laplace hν]
    apply (h k).congr'
    filter_upwards [hu] with a ha
    exact (compactP_power_eq_laplace ha k).symm
  have hh := (decode_cont 1 (compactP_has_finite_frequencies ν)).tendsto.comp hcomp
  rw [decode_compact zero_lt_one hν] at hh
  apply hh.congr'
  filter_upwards [hu] with a ha
  exact decode_compact zero_lt_one ha

theorem cold_laplace_unique {u v : SpectrumP} (hu : NonnegFreq u) (hv : NonnegFreq v)
    (h : ∀ k : ℕ,coldLaplaceLag u k=coldLaplaceLag v k) : u=v := by
  have he : Tendsto (fun _ : ℕ=>u) atTop (𝓝 v) :=
    cold_weak_of_laplace (Eventually.of_forall fun _=>hu) hv (fun k=>by
      rw [←h k]
      exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds he

end SK
end

#print axioms SK.compactP_limit_of_monomials
#print axioms SK.cold_weak_of_laplace
#print axioms SK.cold_laplace_unique
