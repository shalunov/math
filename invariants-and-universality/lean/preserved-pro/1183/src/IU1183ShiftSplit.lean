module
public import IU1183ShiftReindex
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

namespace Shift
/-- A backward shift and its head. The range condition is used at the
endpoint where the second output of the coordinate change disappears. -/
structure Splitting (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  D : H →ₗ[ℝ] H
  P : H →ₗ[ℝ] H
  norm : ∀ q, ‖q‖ ^ 2 = ‖D q‖ ^ 2 + ‖P q‖ ^ 2
  onto : ∀ x y, ∃ q, D q = x ∧ P q = y
  dense : DenseRange (fun q => q - D q)

variable {I : Type u}

private def cut (e : ℕ × I ≃ I) : I ⊕ I ≃ I where
  toFun := Sum.elim (fun i => e ((e.symm i).1 + 1,(e.symm i).2)) (fun i => e (0,i))
  invFun := fun i => match e.symm i with
    | (0,j) => Sum.inr j
    | (n+1,j) => Sum.inl (e (n,j))
  left_inv := by
    rintro (i|i)
    · simp
    · simp
  right_inv := by
    intro i
    obtain ⟨⟨n,j⟩,rfl⟩ := e.surjective i
    cases n <;> simp

private theorem dense_sub (e : ℕ × I ≃ I)
    (D : ℓ²(I,ℝ) →ₗ[ℝ] ℓ²(I,ℝ))
    (hD : ∀ x i, D x i = x (cut e (.inl i))) :
    DenseRange (fun q => q - D q) := by
  classical
  let A : ℓ²(I,ℝ) →ₗ[ℝ] ℓ²(I,ℝ) := LinearMap.id - D
  let v (i : I) (t : ℝ) : ℓ²(I,ℝ) := lp.single 2 i t
  have hv (i : I) (t : ℝ) : v i t ∈ LinearMap.range A := by
    obtain ⟨⟨n,j⟩,rfl⟩ := e.surjective i
    induction n with
    | zero =>
      have hzero : D (v (e (0,j)) t) = 0 := by
        apply lp.ext
        funext k
        rw [hD]
        exact lp.single_apply_ne _ _ _ (by simp [cut])
      exact ⟨v (e (0,j)) t,by change _ - D _ = _; rw [hzero,sub_zero]; rfl⟩
    | succ n ih =>
      have hnext : D (v (e (n+1,j)) t) = v (e (n,j)) t := by
        apply lp.ext
        funext k
        rw [hD]
        obtain ⟨⟨m,l⟩,rfl⟩ := e.surjective k
        simp [v,lp.single_apply,Pi.single_apply,cut]
      have hd : A (v (e (n+1,j)) t) ∈ LinearMap.range A := LinearMap.mem_range_self A _
      have hsum := (LinearMap.range A).add_mem hd ih
      change v (e (n+1,j)) t - D (v (e (n+1,j)) t) + v (e (n,j)) t ∈ _ at hsum
      rwa [hnext,sub_add_cancel] at hsum
  intro x
  change x ∈ closure (LinearMap.range A : Set _)
  exact mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
    (Eventually.of_forall fun s => (LinearMap.range A).sum_mem fun i _ => hv i _)

theorem splitting (I : Type u) [Infinite I] : Nonempty (Splitting ℓ²(I,ℝ)) := by
  have hcard : #(ℕ × I) = #I := by
    rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,
      Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk I)]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let g := cut e
  let D := restrict (g ∘ Sum.inl) (g.injective.comp Sum.inl_injective)
  let P := restrict (g ∘ Sum.inr) (g.injective.comp Sum.inr_injective)
  refine ⟨⟨D,P,?_,?_,dense_sub e D (fun _ _ => rfl)⟩⟩
  · intro q
    rw [norm_sq,norm_sq,norm_sq,← g.tsum_eq (fun i => ‖q i‖ ^ 2)]
    exact Summable.tsum_sum (f := fun i => ‖q (g i)‖ ^ 2) (summable_sq (D q)) (summable_sq (P q))
  · intro x y
    let z : I ⊕ I → ℝ := Sum.elim x y
    have hz : Summable (fun i => ‖z i‖ ^ 2) :=
      Summable.sum _ (summable_sq x) (summable_sq y)
    let q : ℓ²(I,ℝ) := ⟨z ∘ g.symm,mem_of_sq _ (hz.comp_injective g.symm.injective)⟩
    refine ⟨q,?_,?_⟩
    · apply lp.ext
      funext i
      exact congrArg z (g.symm_apply_apply (.inl i))
    · apply lp.ext
      funext i
      exact congrArg z (g.symm_apply_apply (.inr i))

#print axioms splitting
end Shift
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

