module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKProjectedCrop
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory Topology
open scoped ENNReal Classical ProbabilityTheory
namespace SK
namespace ProjectedOverlap

variable {P : Type} [MeasurableSpace P]

def siteAverage {n : ℕ} (f : P→ℝ) (x : Fin n→P) :=
  (n:ℝ)⁻¹ * ∑ i, f (x i)

theorem siteAverage_meas {n : ℕ} {f : P→ℝ} (hf : Measurable f) :
    Measurable (siteAverage (n:=n) f) :=
  Measurable.const_mul (Finset.measurable_fun_sum _ fun i _=>hf.comp (measurable_pi_apply i)) _

theorem siteAverage_mean (ν : Measure P) [IsProbabilityMeasure ν] {n : ℕ}
    (hn : 0<n) {f : P→ℝ} (hf : Integrable f ν) :
    (∫ x,siteAverage f x ∂iidPaths ν n) = ∫ z,f z ∂ν := by
  have e (i : Fin n) : MeasurePreserving (fun x : Fin n→P=>x i) (iidPaths ν n) ν :=
    measurePreserving_eval _ i
  have eq (i : Fin n) :
      (∫ x : Fin n→P,f (x i) ∂iidPaths ν n) = ∫ z,f z ∂ν :=
    calc
      _ = ∫ z,f z ∂(iidPaths ν n).map (fun x=>x i) :=
        (integral_map (e i).measurable.aemeasurable
          (by rw [(e i).map_eq];exact hf.aestronglyMeasurable)).symm
      _ = _ := by rw [(e i).map_eq]
  unfold siteAverage
  have hi (i : Fin n) : Integrable (fun x : Fin n→P=>f (x i)) (iidPaths ν n) :=
    (e i).integrable_comp_of_integrable hf
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>hi i)]
  simp_rw [eq]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]

theorem siteAverage_variance (ν : Measure P) [IsProbabilityMeasure ν] {n : ℕ}
    (hn : 0<n) {f : P→ℝ} (hf : MemLp f 2 ν) :
    variance (siteAverage f) (iidPaths ν n) = variance f ν/(n:ℝ) := by
  have e : variance (fun x : Fin n→P=>∑ i,f (x i)) (iidPaths ν n) =
      ∑ _ : Fin n,variance f ν := by
    rw [show (fun x : Fin n→P=>∑ i,f (x i)) = ∑ i,fun x : Fin n→P=>f (x i) from by
      funext x; rw [Finset.sum_apply]]
    exact variance_sum_pi (μ:=fun _ : Fin n=>ν) (X:=fun _=>f) (fun _=>hf)
  unfold siteAverage
  rw [variance_const_mul,e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

private theorem tame_memLp (ν : Measure P) [IsProbabilityMeasure ν] {f : P→ℝ} (h : Tame f) :
    MemLp f 2 ν := by
  obtain ⟨C,hC⟩ := h.2
  exact MemLp.of_bound h.1.aestronglyMeasurable C
    (Eventually.of_forall fun p=>by simpa [Real.norm_eq_abs] using hC p)

theorem siteAverage_bad (ν : Measure P) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0<n)
    {f : P→ℝ} (hf : Tame f) {δ : ℝ} (hδ : 0<δ) :
    (iidPaths ν n).real {x | δ≤|siteAverage f x - (∫ z,f z ∂ν)|} ≤
      (variance f ν / δ^2)/(n:ℝ) := by
  have e (i : Fin n) : MeasurePreserving (fun x : Fin n→P=>x i) (iidPaths ν n) ν :=
    measurePreserving_eval _ i
  have hLp := tame_memLp ν hf
  have hAvg : MemLp (siteAverage f) 2 (iidPaths ν n) :=
    (memLp_finsetSum _ (fun i _=>hLp.comp_measurePreserving (e i))).const_mul _
  have h := meas_ge_le_variance_div_sq hAvg hδ
  rw [siteAverage_mean ν hn (tame_int hf),siteAverage_variance ν hn hLp] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg
    (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)) (sq_nonneg _))] at ht
  simpa only [Measure.real,div_div, mul_comm ((n:ℝ))] using ht

/-- A simultaneous positive-mass crop of any finite family of
bounded physical one-site averages. No changing n-dependent rank. -/
theorem finite_siteAverage_crop {I : Type} [Fintype I]
    (ν : Measure P) [IsProbabilityMeasure ν] (f : I→P→ℝ) (hf : ∀ j,Tame (f j))
    (δ : I→ℝ) (hδ : ∀ j,0<δ j) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n→P), MeasurableSet S ∧
      1/2≤(iidPaths ν n).real S ∧
      ∀ x∈S,∀ j,|siteAverage (f j) x-(∫ z,f j z ∂ν)|<δ j := by
  let K := ∑ j,variance (f j) ν/(δ j)^2
  have ht : Tendsto (fun n : ℕ=>K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn hnK
  let B (j : I) := {x : Fin n→P | δ j≤|siteAverage (f j) x-(∫ z,f j z ∂ν)|}
  have hm (j : I) : MeasurableSet (B j) :=
    measurableSet_le measurable_const (((siteAverage_meas (hf j).1).sub measurable_const).abs)
  let U := ⋃ j,B j
  let S := Uᶜ
  have hmU : MeasurableSet U := MeasurableSet.iUnion hm
  have hs : MeasurableSet S := hmU.compl
  refine ⟨S,hs,?_,?_⟩
  · change 1/2≤(iidPaths ν n).real Uᶜ
    rw [measureReal_compl (μ:=iidPaths ν n) hmU,probReal_univ]
    have h₁ := measureReal_iUnion_fintype_le (μ:=iidPaths ν n) B
    have h₂ := (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>siteAverage_bad ν hn (hf j) (hδ j)))
    rw [← Finset.sum_div] at h₂
    exact (by linarith only [h₁,h₂,hnK] :
      1/2≤1-(iidPaths ν n).real U)
  · intro x hx j
    apply lt_of_not_ge
    intro hj
    exact hx (Set.mem_iUnion.mpr ⟨j,hj⟩)

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.siteAverage_mean
#print axioms SK.ProjectedOverlap.siteAverage_variance
#print axioms SK.ProjectedOverlap.siteAverage_bad
#print axioms SK.ProjectedOverlap.finite_siteAverage_crop
