module
public import IU1183ShiftReindex
public import IU1183Sphere
public import IU1183HilbertEmbedding
import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
open scoped Cardinal lp ENNReal Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1600000
universe u v
namespace HilbertApprox

abbrev Blocks (H : Type u) [NormedAddCommGroup H] := ℓ²(ℕ,H)

variable {I : Type u}

private theorem block_sq (x : Blocks ℓ²(I,ℝ)) :
    Summable (fun k : ℕ × I => ‖x k.1 k.2‖ ^ 2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun n => Shift.summable_sq (x n),?_⟩
  simp_rw [← Shift.norm_sq]
  simpa using (lp.memℓp x).summable (by norm_num)

/-- Flatten countably many Hilbert blocks isometrically. -/
private def flatten (I : Type u) : Blocks ℓ²(I,ℝ) ≃ₗᵢ[ℝ] ℓ²(ℕ × I,ℝ) where
  toFun x := ⟨fun k => x k.1 k.2,Shift.mem_of_sq _ (block_sq x)⟩
  invFun y :=
    let x (n : ℕ) := Shift.restrict (fun i : I => (n,i)) (fun _ _ h => (Prod.ext_iff.mp h).2) y
    ⟨x,by
      apply memℓp_gen
      have h : Summable fun n => ‖x n‖ ^ 2 := by
        simp_rw [Shift.norm_sq]
        exact ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (Shift.summable_sq y)).2
      simpa using h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    let y : ℓ²(ℕ × I,ℝ) := ⟨fun k => x k.1 k.2,Shift.mem_of_sq _ (block_sq x)⟩
    have h : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Shift.norm_sq,(Shift.summable_sq y).tsum_prod]
      change (∑' n, ∑' i, ‖x n i‖ ^ 2) = _
      simp_rw [← Shift.norm_sq]
      symm
      simpa using lp.norm_rpow_eq_tsum (by norm_num) x
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg y, norm_nonneg x]

theorem block_homeo (I : Type u) [Infinite I] :
    Nonempty (Blocks ℓ²(I,ℝ) ≃ₜ ℓ²(I,ℝ)) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(ℕ × I) = #I by
    rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,
      Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk I)])
  exact ⟨(flatten I).toHomeomorph.trans (l2_reindex e)⟩

private theorem pad {J : Type u} :
    ∃ e : ℓ²(J,ℝ) → ℓ²(J ⊕ I,ℝ), IsClosedEmbedding e := by
  let z (x : ℓ²(J,ℝ)) : J ⊕ I → ℝ := Sum.elim x 0
  have hz (x) : Summable fun j => ‖z x j‖ ^ 2 :=
    Summable.sum _ (Shift.summable_sq x) (by simp [z,Function.comp_def])
  let e (x : ℓ²(J,ℝ)) : ℓ²(J ⊕ I,ℝ) := ⟨z x, Shift.mem_of_sq _ (hz x)⟩
  have norm (x : ℓ²(J,ℝ)) : ‖e x‖ = ‖x‖ := by
    have he : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Shift.norm_sq,Shift.norm_sq,Summable.tsum_sum (f := fun i => ‖e x i‖ ^ 2)
        (Shift.summable_sq x) (by simp [e,z,Function.comp_def])]
      simp [e,z]
    nlinarith [norm_nonneg x,norm_nonneg (e x)]
  refine ⟨e,Isometry.isClosedEmbedding (Isometry.of_dist_eq fun x y => ?_)⟩
  have eq : e x - e y = e (x-y) := by
    apply lp.ext
    funext i
    cases i with
    | inl j => rfl
    | inr i => exact sub_zero (0:ℝ)
  rw [dist_eq_norm,dist_eq_norm,eq,norm]

theorem universal (I : Type u) [Infinite I] {D : Type u} [TopologicalSpace D]
    [IsCompletelyMetrizableSpace D] (hd : metricDensity D ≤ metricDensity ℓ²(I,ℝ)) :
    ∃ g : D → ℓ²(I,ℝ), IsClosedEmbedding g := by
  let := upgradeIsCompletelyMetrizable D
  obtain ⟨A,hA,ha⟩ := (metricDensity_isLeast D).1
  obtain ⟨e,he⟩ := hilbert_closed_embedding hA
  have hi := Cardinal.aleph0_le_mk I
  have hk : #(ℕ × A) ≤ #I := by
    rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,ha]
    exact (mul_le_mul' le_rfl (hd.trans_eq (l2_density I))).trans_eq
      (Cardinal.aleph0_mul_eq hi)
  obtain ⟨σ⟩ := Cardinal.eq.mp (show #((ℕ × A) ⊕ I) = #I by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.add_eq_right hi hk])
  obtain ⟨f,hf⟩ := pad (J := ℕ × A) (I := I)
  exact ⟨_,(l2_reindex σ).isClosedEmbedding.comp (hf.comp he)⟩

/-- Use two different fixed coordinates before passing to the sphere, so
the two closed unit codes have disjoint images. -/
theorem tags (I : Type u) [Infinite I] :
    ∃ a b : ℓ²(I,ℝ) → ℓ²(I,ℝ), IsClosedEmbedding a ∧ IsClosedEmbedding b ∧
      (∀ x, ‖a x‖ = 1) ∧ (∀ x, ‖b x‖ = 1) ∧ ∀ x y, a x ≠ b y := by
  let H : Type u := ℓ²(I,ℝ)
  obtain ⟨r⟩ := block_homeo I
  obtain ⟨s⟩ := sphere_homeo I
  let t (x : Blocks H) := (s (r x)).val
  have ht : IsClosedEmbedding t :=
    isClosed_sphere.isClosedEmbedding_subtypeVal.comp (s.isClosedEmbedding.comp r.isClosedEmbedding)
  let v (n : ℕ) (x : H) : Blocks H := lp.single 2 n x
  have hv (n) : Isometry (v n) := lp.isometry_single (E := fun _ : ℕ => H) (p := 2) n
  let x : H := (s 0).val
  let y : H := 0
  have hxy : x ≠ y := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp (s 0).property).trans_ne one_ne_zero)
  let a (z : H) := t (v 0 z + v 1 x)
  let b (z : H) := t (v 0 z + v 1 y)
  have emb (k : H) : IsClosedEmbedding (fun z => t (v 0 z + v 1 k)) :=
    ht.comp ((isometry_add_right (v 1 k)).isClosedEmbedding.comp (hv 0).isClosedEmbedding)
  refine ⟨a,b,emb x,emb y,fun z => mem_sphere_zero_iff_norm.mp (s _).property,
    fun z => mem_sphere_zero_iff_norm.mp (s _).property,?_⟩
  intro p q h
  have h' : v 0 p + v 1 x = v 0 q + v 1 y := ht.injective h
  have hu := congrArg (fun w : Blocks H => w 1) h'
  exact hxy (by simpa [v,lp.single_apply,Pi.single_apply] using hu)

#print axioms block_homeo
#print axioms universal
#print axioms tags
end HilbertApprox
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
