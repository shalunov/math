module
public import SKCloneActualRadiusResidual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace BigOperators
namespace SK

theorem clone_equal_weight_overlap_lower {m : ℕ} (hm : 0<m) (q ε : ℝ)
    (R : Fin m→ℝ) (A : Fin m×Fin m→ℝ)
    (hR : ∀ j,q-ε≤R j) (hA : ∀ j k,j≠k→A (j,k)≤q) :
    q-2*ε-(1-q)/(m:ℝ) ≤
      2*(∑ j,(m:ℝ)⁻¹*R j)-
        reflectPanelQuad (fun _=>(m:ℝ)⁻¹) (fun j=>if j.1=j.2 then 1 else A j) := by
  let c := (m:ℝ)⁻¹
  have hc : 0≤c := by dsimp [c]; positivity
  have hn : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs : ∑ _ : Fin m,c=1 := by
    rw [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact mul_inv_cancel₀ hn
  have hC : q-ε≤∑ j,c*R j := by
    calc
      _ = ∑ _ : Fin m,c*(q-ε) := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hR i) hc
  let U (j : Fin m×Fin m) : ℝ := if j.1=j.2 then 1 else A j
  have hU (j k : Fin m) : U (j,k)≤q+(if k=j then 1-q else 0) := by
    by_cases h : j=k
    · subst k; simp [U]
    · simpa [U,h,Ne.symm h] using hA j k h
  have e₁ (j : Fin m) : (∑ k : Fin m,c*c*(q+(if k=j then 1-q else 0))) =
      c*c*((m:ℝ)*q+(1-q)) := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin,Finset.sum_ite_eq']
    simp
  have hQ : reflectPanelQuad (fun _=>c) U ≤ q+(1-q)/(m:ℝ) := by
    unfold reflectPanelQuad
    refine (Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun k _=>
      mul_le_mul_of_nonneg_left (hU j k) (mul_nonneg hc hc)).trans_eq ?_
    simp_rw [e₁,Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    unfold c
    field_simp
  change q-2*ε-(1-q)/(m:ℝ) ≤ 2*(∑ j,c*R j)-reflectPanelQuad (fun _=>c) U
  linarith only [hC,hQ]

/-- The minimal top-neighbor property of one and the same actual
retained scalar matrix. It is not automatically inherited from a
different scalar marginal produced by a different conditioning. -/
def cloneSameLawTopNeighbors {β : ℝ} (hβ : 0<β) (x : CloneRetained) (a : ℕ) (q : ℝ) : Prop :=
  ∀ m : ℕ,0<m → ∃ r : Fin m ↪ ℕ,
    (∀ j,r j≠a) ∧ (∀ j,q-(m:ℝ)⁻¹≤cloneRetainedScalar hβ x a (r j)) ∧
      (∀ j k,j≠k→cloneRetainedScalar hβ x (r j) (r k)≤q)

theorem clone_actual_top_le_dual_radius_of_same_law_neighbors {β : ℝ}
    (hβ : 0<β) (x : CloneRetained) (a : ℕ) {q : ℝ} (hq : q≤1)
    (hN : cloneSameLawTopNeighbors hβ x a q) (hB : BddAbove (cloneDualRadiusCandidates hβ x a)) :
    q≤cloneActualDualRadius hβ x a := by
  let s := cloneActualDualRadius hβ x a
  have hε (m : ℕ) (hm : 0<m) : q-(3-q)/(m:ℝ)≤s := by
    obtain ⟨r,hr,hR,hA⟩ := hN m hm
    let c := (m:ℝ)⁻¹
    let v := 2*(∑ j,c*cloneRetainedScalar hβ x a (r j))-
      reflectPanelQuad (fun _=>c) (fun j=>if j.1=j.2 then 1 else cloneRetainedScalar hβ x (r j.1) (r j.2))
    have hCv : v∈cloneDualRadiusCandidates hβ x a := ⟨m,r,hr,fun _=>c,rfl⟩
    have hlo := clone_equal_weight_overlap_lower hm q c
      (fun j=>cloneRetainedScalar hβ x a (r j))
      (fun j=>cloneRetainedScalar hβ x (r j.1) (r j.2)) hR hA
    change q-2*c-(1-q)/(m:ℝ)≤v at hlo
    have e : q-(3-q)/(m:ℝ)=q-2*c-(1-q)/(m:ℝ) := by simp only [c,div_eq_mul_inv]; ring
    rw [e]
    exact hlo.trans (le_csSup hB hCv)
  by_contra! h
  have hp : 0<q-s := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt ((3-q)/(q-s))
  have hM : (0:ℝ)<m := (div_pos (by linarith) hp).trans hm
  have hm0 : 0<m := by exact_mod_cast hM
  have hc : (3-q)/(m:ℝ)<q-s := by
    apply (div_lt_iff₀ hM).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp hm
  have hh := hε m hm0
  linarith only [hc,hh]

/-- No directing-measure construction is required once the genuine
same-law neighbor property has been proved. Applied to the original
conditioned retained law, this is the (q\le s_{dual}\le H(β/2))
join, not a proof that a selected scalar law supplies the neighbors. -/
theorem clone_original_top_le_midpoint_of_same_law_neighbors {Γ β : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ (a : ℕ) (q : ℝ),q≤1→cloneSameLawTopNeighbors hβ x a q→
      q≤cloneActualDualRadius hβ x a ∧
      cloneActualDualRadius hβ x a≤cloneCanonicalLag Γ hβ (x.1 (a,a)) (β/2) := by
  filter_upwards [clone_actual_reflected_dual_radius_lower hΓ hβ N hN i hρ,
    clone_original_reflected_dual_radius_residual hΓ hβ N hN i hρ] with x hx hres
  intro a q hq hCn
  have hB : BddAbove (cloneDualRadiusCandidates hβ x a) := by
    refine ⟨cloneCanonicalLag Γ hβ (x.1 (a,a)) (β/2),?_⟩
    rintro z ⟨m,r,hr,v,rfl⟩
    have hU : β/4∈Icc (0:ℝ) (β/2) := ⟨by positivity,by linarith [hβ.le]⟩
    have e := hx a 1 m r hr (fun _=>β/4) (fun _=>1) v (fun _=>hU)
    simpa [reflectPanelQuad,show β/4+β/4=β/2 by ring] using e
  exact ⟨clone_actual_top_le_dual_radius_of_same_law_neighbors hβ x a hq hCn hB,(hres a).2.1⟩

end SK
end
end
#print axioms SK.clone_equal_weight_overlap_lower
#print axioms SK.clone_actual_top_le_dual_radius_of_same_law_neighbors
#print axioms SK.clone_original_top_le_midpoint_of_same_law_neighbors
