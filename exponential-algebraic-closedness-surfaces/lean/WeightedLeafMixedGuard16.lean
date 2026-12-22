module
public import WeightedLeafAx16
public import StrictGenericFiber15
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
variable {R:Type}[CommRing R][Algebra ℂ R] {r s d N:ℕ}
theorem fiber_aeval {α β:Type} (P:MvPolynomial (β⊕α) ℂ)(a:α→R)(b:β→R):
    aeval (R:=R) b (map (aeval (R:=ℂ) a).toRingHom (sumAlgEquiv ℂ β α P))=aeval (Sum.elim b a) P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i ih=>cases i <;> simp only [map_mul,ih,aeval_X,Sum.elim_inl,Sum.elim_inr] <;> simp [sumAlgEquiv_X_inl,sumAlgEquiv_X_inr]

/-- One algebraic guard is enough at every place of a mixed affine
map. When the marked outputs of a second field-valued place are fixed,
its free outputs obey a nontrivial polynomial relation *over ℂ*. -/
theorem mixed_guard (a:Fin r→R)(b:Fin s→R)(hi:AlgebraicIndependent ℂ a)
    (dep:¬AlgebraicIndependent ℂ (Sum.elim b a)):
    ∃G:MvPolynomial (Fin r) ℂ,aeval a G≠0 ∧
    ∀u:Fin r→ℂ,eval u G≠0→∀(K:Type)[Field K][Algebra ℂ K](φ:R→ₐ[ℂ]K),
      (∀j,φ (a j)=algebraMap ℂ K (u j))→¬ AlgebraicIndependent ℂ (φ∘b):=by
  classical
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨P,z,np⟩:=dep
  let Q:=sumAlgEquiv ℂ (Fin s) (Fin r) P
  obtain ⟨i,hn⟩:=exists_coeff_ne_zero (show Q≠0 from (sumAlgEquiv ℂ (Fin s) (Fin r)).map_ne_zero_iff.mpr np)
  refine ⟨Q.coeff i,fun eq=>hn (hi.eq_zero_of_aeval_eq_zero _ eq),?_⟩
  intro u un K _ _ φ fix ind
  let H:=map (eval u) Q
  have neq:H≠0:=by intro eq;apply un;rw [←coeff_map,show map (eval u) Q=0 from eq];simp
  apply neq
  apply ind.eq_zero_of_aeval_eq_zero
  have van:=congrArg φ z
  rw [comp_aeval_apply,map_zero] at van
  let w:Fin r→K:=algebraMap ℂ K∘u
  have pair:(fun i=>φ ((Sum.elim b a) i))=Sum.elim (φ∘b) w:=by
    funext j;cases j with |inl _=>rfl |inr j=>exact fix j
  rw [pair,←fiber_aeval] at van
  have tr:(aeval (R:=ℂ) w).toRingHom=(algebraMap ℂ K).comp (eval u):=by
    ext i <;> simp [w]
  change eval₂ (algebraMap ℂ K) (φ∘b) (map (eval u) Q)=0
  rw [eval₂_map]
  change eval₂ (RingHom.id K) (φ∘b) (map (aeval (R:=ℂ) w).toRingHom Q)=0 at van
  simpa only [eval₂_map,RingHom.id_comp,tr] using van
end EAC.ResultI.Weighted15.Leaf16
end
