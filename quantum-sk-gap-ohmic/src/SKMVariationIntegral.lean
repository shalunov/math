module
public import SKMTrialUpper

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

variable {g : ℝ → ℝ → ℝ} {η : ℝ → ProbabilityMeasure ℝ} {r₀ : ℝ}

def afterLeaf (f : ℝ → ℝ) (y : ↥Band) (t : ℝ) := if y.val ≤ t then f t else 0

theorem after_integral (f : ℝ → ℝ) (hu : 0 ≤ u.val) :
    (∫ t, afterLeaf f u t ∂clock) = ∫ t in u.val..1, f t := by
  have e : afterLeaf f u = (Set.Ici u.val).indicator f := by
    ext t; simp [afterLeaf,Set.indicator]
  have a : Set.Ioi u.val ∩ Set.Ioc 0 1 = Set.Ioc u.val 1 := by
    ext t
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.trans_lt h.1,h.2⟩⟩
  rw [e,integral_indicator measurableSet_Ici,clock,Measure.restrict_restrict measurableSet_Ici,
    intervalIntegral.integral_of_le u.property.2]
  exact setIntegral_congr_set (a ▸ (Ioi_ae_eq_Ici (μ:=volume) (a:=u.val)).symm.inter (ae_eq_refl _))

theorem leaf_weights (α : Measure ↥Band) (f : ℝ → ℝ) (t : ℝ) :
    (∫ y, afterLeaf f y t ∂α) = lawMass α t * f t := by
  have e : (fun y => afterLeaf f y t) =
      {y : ↥Band | y.val ≤ t}.indicator (fun _ => f t) := by
    ext y; simp [afterLeaf,Set.indicator]
  rw [e,integral_indicator (measurableSet_le measurable_subtype_coe measurable_const),
    setIntegral_const,smul_eq_mul]
  rfl

theorem weighted_fubini [IsProbabilityMeasure α] (h : ∀ᵐ y ∂α, 0 ≤ y.val)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => lawMass α t * f t) clock ∧
    (∫ t, lawMass α t * f t ∂clock) = ∫ y, (∫ t in y.val..1, f t) ∂α := by
  have b : Integrable f clock :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=1))).mono_set
      Set.Ioc_subset_Icc_self
  have i : Integrable (Function.uncurry (afterLeaf f)) (α.prod clock) := by
    have e : Function.uncurry (afterLeaf f) =
        {p : ↥Band × ℝ | p.1.val ≤ p.2}.indicator (f ∘ Prod.snd) := by
      ext p; simp [Function.uncurry,afterLeaf,Set.indicator]
    rw [e]
    exact (b.comp_snd α).indicator (measurableSet_le
      (measurable_subtype_coe.comp measurable_fst) measurable_snd)
  simp_rw [← leaf_weights α f]
  refine ⟨i.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f:=afterLeaf f) i]
  exact integral_congr_ae (h.mono fun y hy => after_integral f hy)

theorem potential_variation [IsProbabilityMeasure α] (h : ∀ᵐ y ∂α, 0 ≤ y.val)
    (hS : Continuous S) (hu : 0 ≤ u.val) :
    (∫ t, ((if u.val ≤ t then 1 else 0) - lawMass α t) * (S t - t) ∂clock) =
      scalarPotential S u.val - ∫ y, scalarPotential S y.val ∂α := by
  let f := fun t => S t - t
  have c : Continuous f := hS.sub continuous_id
  have i : Integrable (afterLeaf f u) clock := by
    have b : Integrable f clock :=
      (c.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=1))).mono_set
        Set.Ioc_subset_Icc_self
    rw [show afterLeaf f u = (Set.Ici u.val).indicator f by ext t;simp [afterLeaf,Set.indicator]]
    exact b.indicator measurableSet_Ici
  have b := weighted_fubini h c
  have e (t : ℝ) : ((if u.val ≤ t then 1 else 0) - lawMass α t) * (S t - t) =
      afterLeaf f u t - lawMass α t * f t := by simp [sub_mul,ite_mul,afterLeaf,f]
  simp_rw [e]
  rw [integral_sub i b.1,b.2,after_integral f hu]
  rfl

-- REPORTS
end SK
end
end
#check SK.after_integral
#print axioms SK.after_integral
#check SK.leaf_weights
#print axioms SK.leaf_weights
#check SK.weighted_fubini
#print axioms SK.weighted_fubini
#check SK.potential_variation
#print axioms SK.potential_variation
