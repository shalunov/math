module
public import RelativeSupportDescent14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {K : Type} [Field K] {m r : ℕ}

/-- Failing full rational span leaves space for one more integer-independent
    vector, even if the subgroup spanned by the exponent differences is not
    saturated. -/
theorem rank_lt_of_not_full (N : Submodule ℤ (Row m)) (hn : ¬ FullQ N) :
    Module.finrank ℤ N < m := by
  classical
  unfold FullQ at hn
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  let b := Module.finBasis ℤ N
  let z (i : Fin (Module.finrank ℤ N)) : Row m := (b i).val
  have hz : LinearIndependent ℤ z := b.linearIndependent.map' N.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let y : Option (Fin (Module.finrank ℤ N)) → Row m := fun o => o.elim v z
  have hy : LinearIndependent ℤ y := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq i
    rw [Fintype.sum_option] at eq
    change c none • v + ∑ j, c (some j) • z j = 0 at eq
    have h : c none = 0 := by
      by_contra ne
      apply hv (c none) ne
      rw [show c none • v = -(∑ j, c (some j) • z j) from eq_neg_of_add_eq_zero_left eq]
      exact N.neg_mem (N.sum_mem (fun j _ => N.smul_mem _ (b j).property))
    cases i with
    | none => exact h
    | some j =>
      exact Fintype.linearIndependent_iff.mp hz (fun j => c (.some j)) (by simpa [h] using eq) j
  simpa using hy.fintype_card_le_finrank

theorem support_dimension_positive (F : LaurentRing K m) (hF : Irreducible F) :
    0 < Module.finrank ℤ (supportDirections F) := by
  classical
  have pos : ∃ a ∈ F.coeff.support, ∃ b ∈ F.coeff.support, a ≠ b := by
    apply Finset.one_lt_card.mp
    by_contra! h
    have hn : F.coeff.support.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro e
      exact hF.ne_zero (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp e))
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (le_antisymm h hn.card_pos)
    have eq := sum_coeff_single F
    change (∑ i ∈ F.coeff.support, single i (F.coeff i)) = F at eq
    rw [ha,Finset.sum_singleton] at eq
    apply hF.not_isUnit
    rw [← eq]
    exact unit_single' _ (Finsupp.mem_support_iff.mp (ha ▸ Finset.mem_singleton_self a))
  obtain ⟨a,ha,b,hb,hn⟩ := pos
  let v : supportDirections F := ⟨a-b,Submodule.subset_span ⟨a,ha,b,hb,rfl⟩⟩
  have hv : v ≠ 0 := fun e => hn (sub_eq_zero.mp (congrArg Subtype.val e))
  let w : Fin 1 → supportDirections F := fun _ => v
  have hw : LinearIndependent ℤ w := linearIndependent_unique_iff.mpr hv
  exact (show 1 ≤ Module.finrank ℤ (supportDirections F) by simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank)

/-- Extract the actual integral row matrix that contains the affine support.
    Its positively many rows are independent, and their number is strictly
    smaller than the number of fast torus variables. -/
theorem smaller_row_space (F : LaurentRing K m) (hF : Irreducible F)
    (hn : ¬ FullQ (supportDirections F)) :
    ∃ r, 0 < r ∧ r < m ∧ ∃ (Q : Rows r m) (a : Row m), LinearIndependent ℤ Q.row ∧
      ∀ t ∈ F.coeff.support, t-a ∈ Set.range Q.vecMulLinear.toAddMonoidHom := by
  classical
  let N := supportDirections F
  let b := Module.finBasis ℤ N
  let Q : Rows (Module.finrank ℤ N) m := fun i => (b i).val
  have hh : F.coeff.support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro e
    exact hF.ne_zero (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp e))
  obtain ⟨a,ha⟩ := hh
  refine ⟨Module.finrank ℤ N,support_dimension_positive F hF,rank_lt_of_not_full N hn,Q,a,
    b.linearIndependent.map' N.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective),?_⟩
  intro t ht
  have h : t-a ∈ N := Submodule.subset_span ⟨t,ht,a,ha,rfl⟩
  let v : N := ⟨t-a,h⟩
  refine ⟨fun i => b.repr v i,?_⟩
  funext j
  change (∑ i, b.repr v i * (b i).val j) = _
  have e := congrArg (fun u : Row m => u j) (congrArg N.subtype (b.sum_repr v))
  simp only [map_sum,map_smul,Finset.sum_apply,zsmul_eq_mul] at e
  exact e

end EAC.ResultI.Count.HP.Path.Relative
end
