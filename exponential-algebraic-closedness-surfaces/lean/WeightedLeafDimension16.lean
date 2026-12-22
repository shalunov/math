module
public import WeightedLeafFirst16
@[expose] public section
noncomputable section
open Set Algebra Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
variable {F K:Type} [Field F] [Field K] [Algebra F K]
theorem pencil_transcendental (v:Fin 2→K)(ind:AlgebraicIndependent F v)(c:F):
    Transcendental F (v 0+algebraMap F K c*v 1):=by
  let T:=IntermediateField.adjoin F {v 1}
  have h:=ind.transcendental_adjoin (s:={(1:Fin 2)}) (i:=0) (by simp)
  rw [Set.image_singleton] at h
  have tr:Transcendental T (v 0):=IntermediateField.transcendental_adjoin_iff.mpr h
  let u:T:=⟨v 1,IntermediateField.subset_adjoin F _ (mem_singleton _)⟩
  have a:IsAlgebraic T (algebraMap F K c*v 1):=
    by simpa only [map_mul,← IsScalarTower.algebraMap_apply F T K,show algebraMap T K u=v 1 from rfl] using (isAlgebraic_algebraMap (A:=K) ((algebraMap F T c)*u))
  intro alg
  have z:= (alg.extendScalars (algebraMap F T).injective).sub a
  exact tr (by simpa using z)
theorem simple_degree {t:K}(tr:Transcendental F t):trdeg F (IntermediateField.adjoin F {t})=1:=by
  let T:=IntermediateField.adjoin F {t}
  let u:T:=⟨t,IntermediateField.subset_adjoin F _ (mem_singleton _)⟩
  have ti:Transcendental F u:=fun alg=>tr (IsAlgebraic.algHom T.val alg)
  have ih:AlgebraicIndependent F (fun _:Unit=>u):=algebraicIndependent_unique_type_iff.mpr ti
  exact le_antisymm (by simpa using generated_degree (F:=F) ({t}:Set K)) (by simpa using ih.cardinalMk_le_trdeg)
theorem split_degree {t:K} (tr:Transcendental F t):
    1 + trdeg (IntermediateField.adjoin F {t}) K=trdeg F K:=by
  rw [←simple_degree tr];exact trdeg_add_eq F (IntermediateField.adjoin F {t})
theorem closure_degree (F K:Type)[Field F][Field K][Algebra F K]:
    trdeg (algebraicClosure F K) K=trdeg F K:=by
  let L:=algebraicClosure F K
  have dz:trdeg F L=0:=trdeg_eq_zero_iff.mpr (inferInstanceAs (Algebra.IsAlgebraic F L))
  have eq:=trdeg_add_eq F L (A:=K)
  rw [dz,zero_add] at eq
  exact eq
theorem residual_one (v:Fin 3→K)(ind:AlgebraicIndependent F v)(cap:trdeg F K≤3)(c:F):
    let T:=IntermediateField.adjoin F {v 0}
    let z:=v 1+algebraMap F K c*v 2
    trdeg (algebraicClosure (IntermediateField.adjoin T {z}) K) K=1:=by
  let T:=IntermediateField.adjoin F {v 0}
  let z:=v 1+algebraMap F K c*v 2
  let U:=IntermediateField.adjoin T {z}
  have td:trdeg F T=1:=simple_degree (ind.transcendental 0)
  have zt:Transcendental T z:=pencil_transcendental _ (parameters_over_clock v ind) (algebraMap F T c)
  have ud:trdeg T U=1:=simple_degree zt
  have full:trdeg F K=3:=le_antisymm cap (by simpa using ind.cardinalMk_le_trdeg)
  have eq:1+trdeg T K=3:=(split_degree (ind.transcendental 0)).trans full
  let L:=algebraicClosure U K
  have e2:1+trdeg L K=trdeg T K:=(congrArg (1+·) (closure_degree U K)).trans (split_degree zt)
  rw [←e2] at eq
  change trdeg L K=1
  apply le_antisymm
  · by_contra! gt
    have two:(2:Cardinal)≤trdeg L K:=by
      have h:=Cardinal.natCast_add_one_le_iff (n:=1) |>.mpr gt
      norm_num at h ⊢;exact h
    have bad:=add_le_add_right (add_le_add_right two 1) 1
    rw [eq] at bad;norm_num at bad
  · by_contra! lt
    have zero:=Cardinal.lt_one_iff.mp lt
    rw [zero] at eq;norm_num at eq
end EAC.ResultI.Weighted15.Leaf16
end
