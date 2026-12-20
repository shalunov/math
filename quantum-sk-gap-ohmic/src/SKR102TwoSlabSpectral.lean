module

public import SKR102DoublyStochasticSlabHolder
public import SKOriginalThermalTrace

@[expose] public section


noncomputable section
open scoped ENNReal InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl

variable {I J L E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def r102SlabEigenWeight (e : I→ℝ) (β : ℝ) : I→ℝ := fun i=>Real.exp (-β*e i)

def r102SlabMixedSquare (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E)
    (i : I) (j : J) : ℝ≥0∞ := ENNReal.ofReal (⟪a i,b j⟫_ℝ^2)

theorem r102_slab_parseval_row (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E)
    (i : I) : (∑' j,r102SlabMixedSquare a b i j)=1 := by
  have e (j : J) : ⟪a i,b j⟫_ℝ^2 = ⟪a i,b j⟫_ℝ*⟪b j,a i⟫_ℝ := by
    rw [pow_two,real_inner_comm (b j) (a i)]
  unfold r102SlabMixedSquare
  simp_rw [e]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j=>e j ▸ sq_nonneg _)
    (b.summable_inner_mul_inner (a i) (a i)),
    b.tsum_inner_mul_inner,real_inner_self_eq_norm_sq,a.orthonormal.norm_eq_one,one_pow,ENNReal.ofReal_one]

theorem r102_slab_parseval_col (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E)
    (j : J) : (∑' i,r102SlabMixedSquare a b i j)=1 := by
  have e (i : I) : r102SlabMixedSquare a b i j=r102SlabMixedSquare b a j i := by
    unfold r102SlabMixedSquare
    rw [real_inner_comm]
  simp_rw [e]
  exact r102_slab_parseval_row b a j

theorem r102_slab_spectral_quad (b : HilbertBasis J ℝ E) (e : J→ℝ)
    {C t : ℝ} (hC : ∀ j,-C≤e j) (ht : 0≤t) (v : E) :
    (⟪v,realSpectralHeat b e hC ht v⟫_ℝ) = ∑' j,Real.exp (-t*e j)*⟪v,b j⟫_ℝ^2 := by
  let t2 := t/2
  have ht2 : 0≤t2 := div_nonneg ht (by norm_num)
  have hT : t2+t2=t := by unfold t2; ring
  have HH := (spectral_heat_double_diag b e hC ht2 v).trans
    (realSpectralHeat_norm_sq b e hC ht2 v)
  simpa only [hT,HilbertBasis.repr_apply_apply,real_inner_comm v] using HH

theorem r102_slab_spectral_quad_summable (b : HilbertBasis J ℝ E) (e : J→ℝ)
    {C t : ℝ} (hC : ∀ j,-C≤e j) (ht : 0≤t) (v : E) :
    Summable (fun j=>Real.exp (-t*e j)*⟪v,b j⟫_ℝ^2) := by
  have e₁ (j : J) : ⟪v,b j⟫_ℝ^2=⟪v,b j⟫_ℝ*⟪b j,v⟫_ℝ := by
    rw [pow_two,real_inner_comm (b j) v]
  have h1 : Summable (fun j=>⟪v,b j⟫_ℝ^2) := by
    simp_rw [e₁]
    exact b.summable_inner_mul_inner v v
  refine Summable.of_nonneg_of_le (fun _=>by positivity) ?_ (h1.mul_left (Real.exp (t*C)))
  intro j
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left (hC j) ht]

theorem r102_slab_ordered_diagonal (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E)
    (e : I→ℝ) (f : J→ℝ) {C₁ C₂ s t : ℝ} (h₁ : ∀ i,-C₁≤e i) (h₂ : ∀ j,-C₂≤f j)
    (hs : 0≤s) (ht : 0≤t) (i : I) :
    ENNReal.ofReal (⟪a i,realSpectralHeat a e h₁ hs (realSpectralHeat b f h₂ ht (a i))⟫_ℝ) =
      ∑' j,r102SlabMixedSquare a b i j*ENNReal.ofReal (Real.exp (-s*e i)*Real.exp (-t*f j)) := by
  have ei (v : E) : ⟪a i,realSpectralHeat a e h₁ hs v⟫_ℝ=Real.exp (-s*e i)*⟪a i,v⟫_ℝ := by
    simpa only [HilbertBasis.repr_apply_apply] using realSpectralHeat_repr a e h₁ hs v i
  rw [ei,r102_slab_spectral_quad b f h₂ ht]
  have sumF := r102_slab_spectral_quad_summable b f h₂ ht (a i)
  rw [←sumF.tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
    (fun j=>by positivity) (sumF.mul_left _)]
  apply tsum_congr
  intro j
  unfold r102SlabMixedSquare
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

def r102TwoSlabDiag (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E)
    (e : I→ℝ) (f : J→ℝ) {C₁ C₂ s t : ℝ} (h₁ : ∀ i,-C₁≤e i) (h₂ : ∀ j,-C₂≤f j)
    (hs : 0≤s) (ht : 0≤t) (i : I) : ℝ :=
  ⟪a i,realSpectralHeat a e h₁ hs (realSpectralHeat b f h₂ ht (a i))⟫_ℝ

theorem r102_two_slab_ordered_diag_nonneg (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E)
    (e : I→ℝ) (f : J→ℝ) {C₁ C₂ s t : ℝ} (h₁ : ∀ i,-C₁≤e i) (h₂ : ∀ j,-C₂≤f j)
    (hs : 0≤s) (ht : 0≤t) (i : I) : 0≤r102TwoSlabDiag a b e f h₁ h₂ hs ht i := by
  have ei (v : E) : ⟪a i,realSpectralHeat a e h₁ hs v⟫_ℝ=Real.exp (-s*e i)*⟪a i,v⟫_ℝ := by
    simpa only [HilbertBasis.repr_apply_apply] using realSpectralHeat_repr a e h₁ hs v i
  unfold r102TwoSlabDiag
  rw [ei,r102_slab_spectral_quad b f h₂ ht]
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _=>by positivity))

private theorem slab_rpow_sub (β s : ℝ) (hb : 0<β) (e f : ℝ) :
    Real.exp (-s*e)*Real.exp (-(β-s)*f)=
      (Real.exp (-β*e))^(s/β)*(Real.exp (-β*f))^(1-s/β) := by
  rw [←Real.exp_mul,←Real.exp_mul]
  have h1 : (-β*e)*(s/β)= -s*e := by field_simp
  have h2 : (-β*f)*(1-s/β)= -(β-s)*f := by field_simp
  rw [h1,h2]

set_option maxHeartbeats 1700000 in
/-- Sharp two-slab ordered thermal product, including unrelated energy
bases for the two Hamiltonians and all real nonnegative time fractions.
The countable trace summability is a conclusion, not a cutoff. -/
theorem r102_actual_ordered_two_slab_trace_holder
    (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E) (e : I→ℝ) (f : J→ℝ)
    {C₁ C₂ β s : ℝ} (h₁ : ∀ i,-C₁≤e i) (h₂ : ∀ j,-C₂≤f j)
    (hβ : 0<β) (hs : s∈Set.Icc (0:ℝ) β)
    (eSum : Summable (r102SlabEigenWeight e β)) (fSum : Summable (r102SlabEigenWeight f β))
    (ePos : 0<∑' i,r102SlabEigenWeight e β i) (fPos : 0<∑' j,r102SlabEigenWeight f β j) :
    let D := r102TwoSlabDiag a b e f h₁ h₂ hs.1 (sub_nonneg.mpr hs.2)
    Summable D ∧ 0≤∑' i,D i ∧
      (∑' i,D i) ≤ (∑' i,r102SlabEigenWeight e β i)^(s/β)*
        (∑' j,r102SlabEigenWeight f β j)^(1-s/β) := by
  let D := r102TwoSlabDiag a b e f h₁ h₂ hs.1 (sub_nonneg.mpr hs.2)
  let Z := (∑' i,r102SlabEigenWeight e β i)^(s/β)*(∑' j,r102SlabEigenWeight f β j)^(1-s/β)
  have hZ : 0≤Z := mul_nonneg (Real.rpow_nonneg ePos.le _) (Real.rpow_nonneg fPos.le _)
  have hd (i : I) : 0≤D i := r102_two_slab_ordered_diag_nonneg a b e f h₁ h₂ hs.1 (sub_nonneg.mpr hs.2) i
  have H : (∑' i,ENNReal.ofReal (D i))≤ENNReal.ofReal Z := by
    simp_rw [D,r102TwoSlabDiag,r102_slab_ordered_diagonal,
      slab_rpow_sub β s hβ]
    exact r102_two_slab_doubly_stochastic_holder (r102SlabMixedSquare a b)
      (r102_slab_parseval_row a b) (r102_slab_parseval_col a b)
      (r102SlabEigenWeight e β) (r102SlabEigenWeight f β)
      (fun _=>(Real.exp_pos _).le) (fun _=>(Real.exp_pos _).le) eSum fSum ePos fPos
      ⟨div_nonneg hs.1 hβ.le,(div_le_one hβ).mpr hs.2⟩
  have hfinite : (∑' i,ENNReal.ofReal (D i))≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top H
  have hD : Summable D := by
    have E := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hfinite)
    simpa only [Function.comp_apply,ENNReal.coe_toNNReal_eq_toReal,ENNReal.toReal_ofReal (hd _)] using E
  rw [←ENNReal.ofReal_tsum_of_nonneg hd hD] at H
  exact ⟨hD,tsum_nonneg hd,(ENNReal.ofReal_le_ofReal_iff hZ).mp H⟩

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_slab_ordered_diagonal
#print axioms SK.PhysicalRenewal.Mehl.r102_actual_ordered_two_slab_trace_holder
