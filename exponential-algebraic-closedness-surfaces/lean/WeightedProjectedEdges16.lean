module
public import WeightedExposedRank16
public import WeightedComponentImage16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
variable {F:Type} [Field F] [CharZero F] [Algebra ℂ F] {n m k:ℕ}
variable {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def supportPoly (e:Fin m→Fin n)(p:Fin m→ℚ):BP n:=∑j,C (p j:ℂ)*X (e j)
theorem eval_supportPoly (e:Fin m→Fin n)(p:Fin m→ℚ)(z:Fin n→F):
    aeval z (supportPoly e p)=residueLinear (z∘e) p:=by
  simp [supportPoly,residueLinear_apply]
theorem blockRow_residueEval (e:Fin m→Fin n)(p:I→Fin m→ℚ)(i:I)(x:Vec n):blockRow e p i x=residueLinear (x∘e) (p i):=by
  simp [blockRow,residueLinear_apply,_root_.sum_apply,smul_eq_mul]
theorem projected_edges {Q:Ideal A} (θ:A→ₐ[ℂ]F)(eq:RingHom.ker θ.toRingHom=Q)(c:Fin n→A)
    (e:Fin m↪Fin n)(p:I→Fin m→ℚ)(g:Fin k↪Fin n)(q:J→Fin k→ℚ)(s:Edge p)(v:Edge q)
    (ind:AlgebraicIndependent ℂ (![bank p ((θ∘c)∘e) s,bank q ((θ∘c)∘g) v]:Fin 2→F)):
    Dominant (componentImage Q c) (truePair (blockRow e p) (blockRow g q) (s.val,v.val)):=by
  subst Q
  let P:Fin 2→BP n:=![supportPoly e (edgeDiff p s),supportPoly g (edgeDiff q v)]
  let z:=aeval (R:=ℂ) c∘P
  have ev (x:Vec n):readout P x=truePair (blockRow e p) (blockRow g q) (s.val,v.val) x:=by
    funext j;fin_cases j <;>
      simp [readout,P,truePair,←aeval_eq_eval,eval_supportPoly,edgeDiff,blockRow_residueEval]
  have ie:θ∘z=![bank p ((θ∘c)∘e) s,bank q ((θ∘c)∘g) v]:=by
    funext j;fin_cases j <;>
      simp [z,P,comp_aeval_apply,eval_supportPoly,bank,Function.comp_def]
  have dom:=component_projection θ z (ie ▸ ind)
  intro f pf null u
  apply dom f pf _ u;intro τ mem
  have ee:(fun j=>τ (z j))=readout P (τ∘c):=funext (fun j=>comp_aeval_apply c τ _)
  change f (fun j=>τ (z j))=0
  rw [ee,ev];exact null _ ⟨τ,mem,rfl⟩
end EAC.ResultI.Weighted15.Fan
end
