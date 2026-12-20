module
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace SK

variable {V : Type*} [TopologicalSpace V] [CompactSpace V]
  [MeasurableSpace V] [BorelSpace V]

private theorem clone_int_compact (μ : ProbabilityMeasure V) (f : C(V,ℝ)) :
    Integrable f (μ : Measure V) :=
  (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x=>ContinuousMap.norm_coe_le_norm f x)

private theorem clone_int_continuous (μ : ProbabilityMeasure V) :
    Continuous (fun f : C(V,ℝ)=>∫ x,f x ∂(μ : Measure V)) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,← Real.norm_eq_abs,
    ← integral_sub (clone_int_compact μ f) (clone_int_compact μ g)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (clone_int_compact μ (f-g)).norm
  change (∫ x, ‖(f-g) x‖ ∂(μ : Measure V)) ≤ _
  calc
    _ ≤ ∫ _ : V, ‖f-g‖ ∂(μ : Measure V) :=
      integral_mono hi (integrable_const _) (ContinuousMap.norm_coe_le_norm _)
    _ = _ := by simp

/-- The conditional clone-law argument uses all mixed polynomial
    moments of the single-loop statistics, not merely the separately
    centered first moments. Finite products from a separating family
    determine a probability on the compact state space. -/
theorem clone_compact_law_from_mixed_moments [T2Space V] [HasOuterApproxClosed V]
    {ι : Type*} (F : ι→C(V,ℝ)) (hsep : ∀ x y : V,x≠y→∃ i,F i x≠F i y)
    (μ ν : ProbabilityMeasure V)
    (h : ∀ l : List ι,(∫ x,(l.map F).prod x ∂(μ : Measure V)) =
      ∫ x,(l.map F).prod x ∂(ν : Measure V)) : μ=ν := by
  let A := Algebra.adjoin ℝ (range F)
  let P : Submonoid C(V,ℝ) :=
    { carrier := {f | ∃ l : List ι,(l.map F).prod=f}
      one_mem' := ⟨[],rfl⟩
      mul_mem' := by
        rintro f g ⟨l,rfl⟩ ⟨m,rfl⟩
        exact ⟨l++m,by rw [List.map_append,List.prod_append]⟩ }
  have hP : Submonoid.closure (range F) ≤ P := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨[i],by simp⟩
  have heq : ∀ f∈A,(∫ x,f x ∂(μ : Measure V))=∫ x,f x ∂(ν : Measure V) := by
    intro f hf
    have hm : f ∈ Submodule.span ℝ (Submonoid.closure (range F) : Set C(V,ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hf
    refine Submodule.span_induction (p:=fun f _=>(∫ x,f x ∂(μ : Measure V)) =
      ∫ x,f x ∂(ν : Measure V)) ?_ ?_ ?_ ?_ hm
    · intro f hF
      obtain ⟨l,rfl⟩ := hP hF
      exact h l
    · simp
    · intro f g _ _ hf hg
      simp only [ContinuousMap.add_apply,integral_add (clone_int_compact μ f) (clone_int_compact μ g),
        integral_add (clone_int_compact ν f) (clone_int_compact ν g),hf,hg]
    · intro c f _ hf
      simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,hf]
  have hs : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hsep x y hxy
    exact ⟨F i,⟨F i,Algebra.subset_adjoin (mem_range_self i),rfl⟩,hi⟩
  have hclosed : IsClosed {f : C(V,ℝ) | (∫ x,f x ∂(μ : Measure V)) =
      ∫ x,f x ∂(ν : Measure V)} := isClosed_eq (clone_int_continuous μ) (clone_int_continuous ν)
  have hfull (f : C(V,ℝ)) : (∫ x,f x ∂(μ : Measure V)) =
      ∫ x,f x ∂(ν : Measure V) := by
    refine closure_minimal heq hclosed ?_
    exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hs f
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f=>hfull f.toContinuousMap)

/-- The mean lies in the exact closed interval, including the two
    original constant-spin atoms. -/
abbrev CloneMeanInterval := Set.Icc (-1:ℝ) 1

local instance : CompactSpace CloneMeanInterval := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : MeasurableSpace (ProbabilityMeasure CloneMeanInterval) := borel _
local instance : BorelSpace (ProbabilityMeasure CloneMeanInterval) := ⟨rfl⟩

def cloneMeanCoordinate : C(CloneMeanInterval,ℝ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem clone_mean_law_from_powers (μ ν : ProbabilityMeasure CloneMeanInterval)
    (h : ∀ p : ℕ,(∫ x,(x:ℝ)^p ∂(μ : Measure CloneMeanInterval)) =
      ∫ x,(x:ℝ)^p ∂(ν : Measure CloneMeanInterval)) : μ=ν := by
  have hsep : ∀ x y : CloneMeanInterval, x≠y→∃ _ : Unit,cloneMeanCoordinate x≠cloneMeanCoordinate y :=
    fun x y hxy=>⟨(),fun hxy'=>hxy (Subtype.ext hxy')⟩
  apply clone_compact_law_from_mixed_moments (fun _ : Unit=>cloneMeanCoordinate) hsep μ ν
  intro l
  have hm : (l.map (fun _ : Unit=>cloneMeanCoordinate)).prod=cloneMeanCoordinate^l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
        simp only [List.map_cons,List.prod_cons,ih,List.length_cons,pow_succ,mul_comm]
  rw [hm]
  exact h l.length

def cloneMomentObservable (p : ℕ) : C(ProbabilityMeasure CloneMeanInterval,ℝ) :=
  ⟨fun μ=>∫ x,(x:ℝ)^p ∂(μ : Measure CloneMeanInterval),
    ProbabilityMeasure.continuous_integral_continuousMap
      (cloneMeanCoordinate^p)⟩

/-- This is precisely the random-law moment-determination step of
    R102. It applies to arbitrary probability distributions of the
    one-loop Gibbs mean law. Equality of the products of conditional
    moments, with unrestricted powers and length, gives full equality
    of random measures on the declared interval. -/
theorem clone_random_mean_law_from_mixed_powers
    (μ ν : ProbabilityMeasure (ProbabilityMeasure CloneMeanInterval))
    (h : ∀ l : List ℕ,
      (∫ L,(l.map cloneMomentObservable).prod L ∂(μ : Measure (ProbabilityMeasure CloneMeanInterval))) =
       ∫ L,(l.map cloneMomentObservable).prod L ∂(ν : Measure (ProbabilityMeasure CloneMeanInterval))) :
    μ=ν := by
  apply clone_compact_law_from_mixed_moments cloneMomentObservable _ μ ν h
  intro x y hxy
  by_contra hn
  apply hxy
  apply clone_mean_law_from_powers
  intro p
  exact not_ne_iff.mp (fun hne=>hn ⟨p,hne⟩)

end SK
end
end
#print axioms SK.clone_compact_law_from_mixed_moments

#print axioms SK.clone_mean_law_from_powers
#print axioms SK.clone_random_mean_law_from_mixed_powers
