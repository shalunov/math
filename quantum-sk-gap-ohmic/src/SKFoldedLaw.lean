module
public import SKNoEscape

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable {β : ℝ} {c : ℝ → ℝ}

def thermal (β t x : ℝ) :=
  (Real.exp (-t*x)+Real.exp (-(β-t)*x))/(1+Real.exp (-β*x))

theorem thermal_kms (β t x : ℝ) : (thermal β t x : ℂ) = Micro.kms β t x := by
  simp [thermal,Micro.kms,Complex.ofReal_exp]

theorem thermal_zero (β t : ℝ) : thermal β t 0 = 1 := by norm_num [thermal]

theorem thermal_kernel_cont (β t : ℝ) : Continuous (thermal β t) := by
  unfold thermal;exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

def fromX (β : ℝ) (x : CompactX) := -Real.log x.val / β

theorem fromX_meas (β : ℝ) : Measurable (fromX β) := by unfold fromX;fun_prop

theorem fromX_test (hb : 0 < β) (t : ℝ) (x : CompactX) (p : 0 < x.val) :
    thermal β t (fromX β x) = testK (t/β) x := by
  rw [thermal,testK,ratioK,fromX,Real.rpow_def_of_pos p,Real.rpow_def_of_pos p,
    show -t*(-Real.log x.val / β) = Real.log x.val * (t / β) by ring,
    show -(β-t)*(-Real.log x.val / β) = Real.log x.val * (1-t / β) by field_simp,
    show -β*(-Real.log x.val / β) = Real.log x.val by field_simp,Real.exp_log p]

structure FoldedLaw (β : ℝ) (c : ℝ → ℝ) (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  support : ∀ᵐ x ∂ν, 0 ≤ x
  value : ∀ t ∈ Icc 0 β, c t = ∫ x, thermal β t x ∂ν

theorem folding_exists (hb : 0 < β) (h : Foldable β c) : ∃ ν, FoldedLaw β c ν := by
  obtain ⟨ρ,e⟩ := compact_law hb h
  have a := no_escape h e
  let ν := (ρ : Measure CompactX).map (fromX β)
  have pr : IsProbabilityMeasure ν := ((Measure.isProbabilityMeasure_map_iff (fromX_meas β).aemeasurable).2 inferInstance)
  refine ⟨ν,pr,?_,fun t ht => ?_⟩
  · unfold ν
    apply (ae_map_iff (fromX_meas β).aemeasurable measurableSet_Ici).mpr
    exact Eventually.of_forall fun x => div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)) hb.le
  have u : ∀ v ∈ Set.Icc (0:ℝ) 1, (∫ x, testK v x ∂(ρ : Measure CompactX)) = c (β*v) := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl|l
    · have k : testK 0 = fun _ => 1 := by
        ext x
        simp [testK,ratioK,div_self (by have := x.property.1;positivity : 1+x.val ≠ 0)]
      simp [k,h.start]
    rcases hv.2.eq_or_lt with rfl|r
    · have k : testK 1 = fun _ => 1 := by
        ext x
        simp [testK,ratioK,add_comm x.val,div_self (by have := x.property.1;positivity : 1+x.val ≠ 0)]
      have b : c β = 1 := by simpa [h.start] using h.symm 0 ⟨le_rfl,hb.le⟩
      simp [k,b]
    exact e v ⟨l,r⟩
  unfold ν
  rw [integral_map (fromX_meas β).aemeasurable (thermal_kernel_cont β t).aestronglyMeasurable,
    integral_congr_ae (a.mono (fun x hx => fromX_test hb t x hx)),
    u _ ⟨div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩,mul_div_cancel₀ _ hb.ne']

-- REPORTS
end SK
end
end
#check SK.thermal_kms
#print axioms SK.thermal_kms
#check SK.thermal_zero
#print axioms SK.thermal_zero
#check SK.thermal_kernel_cont
#print axioms SK.thermal_kernel_cont
#check SK.fromX_meas
#print axioms SK.fromX_meas
#check SK.fromX_test
#print axioms SK.fromX_test
#check SK.folding_exists
#print axioms SK.folding_exists
