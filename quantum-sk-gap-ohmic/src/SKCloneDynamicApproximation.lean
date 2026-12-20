module
public import SKCloneClockRankDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {I : Type} [Fintype I]

def cloneRankSpan (u : I→ClockVector) : Submodule ℝ Kern :=
  Submodule.span ℝ (Set.range (fun ij : I×I=>clockRank (u ij.1) (u ij.2)))

set_option linter.unusedSectionVars false in
theorem clone_rank_span_contains (u : I→ClockVector) (i j : I) :
    clockRank (u i) (u j) ∈ cloneRankSpan u := Submodule.subset_span ⟨⟨i,j⟩,rfl⟩

theorem clone_rank_span_sum (u : I→ClockVector) (a b : I→ℝ) :
    clockRank (∑ i,a i • u i) (∑ j,b j • u j) ∈ cloneRankSpan u := by
  let C := ∑ i,∑ j,(a i*b j) • clockRank (u i) (u j)
  have e : clockRank (∑ i,a i • u i) (∑ j,b j • u j)=C := by
    apply sub_eq_zero.mp
    apply clone_rank_separates_kernel
    intro r s
    simp only [C,inner_sub_right,clone_clock_rank_inner,inner_sum,real_inner_smul_right]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  exact (cloneRankSpan u).sum_mem fun i _=> (cloneRankSpan u).sum_mem fun j _=>
    (cloneRankSpan u).smul_mem _ (clone_rank_span_contains u i j)

theorem clone_projected_rank_agrees (u : I→ClockVector) (hu : Orthonormal ℝ u)
    (A : Kern) (i j : I) :
    inner ℝ (clockRank (u i) (u j)) (cloneDynamicFiniteKernel u A) =
      inner ℝ (clockRank (u i) (u j)) A := by
  rw [clone_dynamic_finite_inner]
  have ho := orthonormal_iff_ite.mp hu
  simp_rw [ho]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [cloneDynamicClockMatrix]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

theorem clone_projection_best (u : I→ClockVector) (hu : Orthonormal ℝ u)
    (A B : Kern) (hB : B∈cloneRankSpan u) :
    ‖A-cloneDynamicFiniteKernel u A‖≤‖A-B‖ := by
  let C := cloneDynamicFiniteKernel u A
  have hC : C∈cloneRankSpan u :=
    (cloneRankSpan u).sum_mem fun i _=>(cloneRankSpan u).sum_mem fun j _=>
      (cloneRankSpan u).smul_mem _ (clone_rank_span_contains u i j)
  have ho : A-C∈(cloneRankSpan u)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    apply Submodule.span_induction
      (p:=fun z _=>inner ℝ z (A-C)=0) _ _ _ _ hz
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      rw [inner_sub_right,clone_projected_rank_agrees u hu A i j,sub_self]
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left,ha,hb,add_zero]
    · intro a z _ hz
      rw [real_inner_smul_left,hz,mul_zero]
  have hh := Submodule.inner_left_of_mem_orthogonal
    ((cloneRankSpan u).sub_mem hC hB) ho
  have e : A-B=(A-C)+(C-B) := by abel
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [e]
  simp only [sq]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hh]
  linarith only [mul_self_nonneg ‖C-B‖]

/-- Any real strong two-clock kernel is approximated by an actual
    finite Hilbert compression whose one-clock basis span contains
    the unit constant. For original positive A, the separate
    positivity theorem makes every returned compression an
    admissible residual; this is not an arbitrary signed finite rank. -/
theorem clone_dynamic_clock_strong_approx (A : Kern) {ε : ℝ} (hε : 0<ε) :
    ∃ (r : ℕ) (u : Fin r→ClockVector), Orthonormal ℝ u ∧
      cloneClockOne ∈ Submodule.span ℝ (Set.range u) ∧
      ‖A-cloneDynamicFiniteKernel u A‖<ε := by
  let S := {K : Kern | ∃ u v : ClockVector,K=clockRank u v}
  have hCl : A∈closure ((Submodule.span ℝ S : Submodule ℝ Kern) : Set Kern) := by
    change A∈(Submodule.span ℝ S).topologicalClosure
    rw [clone_clock_rank_span_dense]
    exact Submodule.mem_top
  obtain ⟨B, hB, hDist⟩ := Metric.mem_closure_iff.mp hCl ε hε
  obtain ⟨T,hTS,hBT⟩ := Submodule.mem_span_finite_of_mem_span hB
  choose a b hab using fun j : T=>hTS j.2
  let V : Set ClockVector := insert cloneClockOne (Set.range a ∪ Set.range b)
  have hV : V.Finite := ((Set.finite_range a).union (Set.finite_range b)).insert _
  let U := Submodule.span ℝ V
  have hU : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ hV
  let v := stdOrthonormalBasis ℝ U
  let u : Fin (Module.finrank ℝ U)→ClockVector := fun j=>(v j : ClockVector)
  have hu : Orthonormal ℝ u := v.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  have href (z : ClockVector) (hz : z∈U) :
      z=∑ j,v.repr ⟨z,hz⟩ j • u j := by
    simpa only [u,Submodule.coe_sum,Submodule.coe_smul] using (congrArg (fun x : U=>(x:ClockVector)) (v.sum_repr ⟨z,hz⟩)).symm
  have hOne : cloneClockOne∈Submodule.span ℝ (Set.range u) := by
    have h1 : cloneClockOne∈U := Submodule.subset_span (mem_insert _ _)
    rw [href _ h1]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  have hhB : B∈cloneRankSpan u := by
    apply (Submodule.span_le.mpr ?_) hBT
    intro K hK
    let j : T := ⟨K,hK⟩
    change (j:Kern) ∈ cloneRankSpan u
    rw [hab j]
    have ha : a j∈U := Submodule.subset_span (mem_insert_of_mem _ (Or.inl (mem_range_self j)))
    have hb : b j∈U := Submodule.subset_span (mem_insert_of_mem _ (Or.inr (mem_range_self j)))
    rw [href _ ha,href _ hb]
    exact clone_rank_span_sum u _ _
  refine ⟨Module.finrank ℝ U,u,hu,hOne,(clone_projection_best u hu A B hhB).trans_lt ?_⟩
  simpa only [dist_eq_norm] using hDist

end SK
end
end
#print axioms SK.clone_projection_best
#print axioms SK.clone_dynamic_clock_strong_approx
