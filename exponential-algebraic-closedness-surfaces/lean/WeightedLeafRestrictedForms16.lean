module
public import WeightedLeafOriginalArc16
@[expose] public section
noncomputable section
open Set Matrix Algebra Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path Count.HP.Path.Forms StrictCone
variable {E:Type}[Field E][Algebra ℂ E][CharZero E]
def resD (L:IntermediateField ℂ E):Derivation ℂ L (FormsOn E):=(d E).compAlgebraMap L
def resSpan (L:IntermediateField ℂ E):Submodule L (FormsOn E):=Submodule.span L (range (resD L))
/-- The full cotangent space restricted from ambient tests to an old subfield
has *old-field* rank bounded by its transcendence degree. -/
theorem res_rank (L:IntermediateField ℂ E):Module.rank L (resSpan L)≤trdeg ℂ L:=by
  obtain ⟨B,base⟩:=(geom L).exists_isBase
  let W:=Submodule.span L (resD L '' B)
  have le:resSpan L≤W:=by
    apply Submodule.span_le.mpr;rintro _ ⟨z,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero W).mp
    apply kill_algebraic (W.mkQ.compDer (resD L)) B
    · intro u hu
      exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨u,hu,rfl⟩)
    · rw [base.closure_eq];exact mem_univ _
  have h:Module.rank L (resSpan L)≤Module.rank L W:=Submodule.rank_mono le
  exact h.trans ((rank_span_le _).trans (mk_image_le.trans (AlgebraicIndependent.matroid_isBase_iff.mp base).cardinalMk_eq_trdeg.le))
theorem d_in (L:IntermediateField ℂ E)(z:L):d E (z:E)∈resSpan L:=Submodule.subset_span ⟨z,rfl⟩
theorem omega_in (L:IntermediateField ℂ E)(x y:L):omega (x:E) (y:E)∈resSpan L:=by
  have eq:omega (x:E) (y:E)=y⁻¹ • d E (y:E)- d E (x:E):=by
    funext δ;change δ (y:E)/(y:E)-δ (x:E)=(y⁻¹:L) • δ (y:E)-δ (x:E)
    simp [Algebra.smul_def,div_eq_mul_inv,mul_comm]
  rw [eq];exact (resSpan L).sub_mem ((resSpan L).smul_mem _ (d_in L y)) (d_in L x)
end EAC.ResultI.Weighted15.Leaf16
end
