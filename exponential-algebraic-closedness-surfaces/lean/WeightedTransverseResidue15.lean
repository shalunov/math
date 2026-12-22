module
public import WeightedTransverseSpread15
public import RelativeDimensionPlace14
@[expose] public section
noncomputable section
open Set Algebra Cardinal
open scoped nonZeroDivisors
namespace EAC.ResultI.Weighted15
open Count.HP.Path.Relative

theorem degree_bound_fin {K A:Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {d:ℕ}
    (b:∀m (z:Fin m→A),AlgebraicIndependent K z → m≤d) : trdeg K A≤d := by
  classical
  obtain ⟨s,h⟩:=exists_isTranscendenceBasis K A
  by_contra! gt
  have big : ((d+1:ℕ):Cardinal)≤#s :=by
    rw [h.cardinalMk_eq_trdeg,Nat.cast_add,Nat.cast_one]
    exact Cardinal.natCast_add_one_le_iff.mpr gt
  rw [←Cardinal.mk_fin] at big
  obtain ⟨i⟩:=(Cardinal.le_def _ _).mp big
  have no:=b (d+1) _ (h.1.comp i i.injective)
  omega

/-- The upper bound for the actual residue field, including all of its
fractions, drops by one along the physical nonzero time cut. -/
theorem cut_residue_degree {K A:Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] {d:ℕ} (Q:Ideal A) [Q.IsPrime] (t:A) (nz:t≠0) (zero:t∈Q)
    (b:∀m (z:Fin m→A),AlgebraicIndependent K z → m≤d+1) : trdeg K Q.ResidueField≤d := by
  have bd:trdeg K (A⧸Q)≤d:=by
    apply degree_bound_fin
    intro m z hz
    have h:=Slab.cut_dimension (Ideal.Quotient.mkₐ K Q) Ideal.Quotient.mk_surjective nz
      (Ideal.Quotient.eq_zero_iff_mem.mpr zero) b z hz
    omega
  rw [←trdeg_add_eq K (A⧸Q),trdeg_eq_zero_iff.mpr
    (IsLocalization.isAlgebraic (S:=Q.ResidueField) (A⧸Q)⁰),add_zero]
  exact bd

theorem sep_of_dimension {E F:Type} [Field E] [Field F] [Algebra ℂ E]
    [Algebra ℂ F] [Algebra E F] [IsScalarTower ℂ E F] {d:ℕ}
    (x:Fin d→E) (h:AlgebraicIndependent ℂ x) (bound:trdeg ℂ F≤d) : Algebra.IsSeparable E F := by
  have low:(d:Cardinal)≤trdeg ℂ E:=by simpa using h.cardinalMk_le_trdeg
  have up:=trdeg_le_of_injective (IsScalarTower.toAlgHom ℂ E F) (algebraMap E F).injective
  haveI:Algebra.IsAlgebraic E F:=alg_of_equal_finite_degree
    (le_antisymm (up.trans bound) low) (le_antisymm bound (low.trans up))
  letI : CharZero E:=charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  infer_instance

end EAC.ResultI.Weighted15
end
