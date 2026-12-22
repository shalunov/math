module
public import OrdinaryNewtonPolynomial16
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {R:Type*} [CommRing R] {d n:ℕ}
def numeratorTest (A D:R[X]):(R[X])[X]:=C X * D.map C - A.map C
/-- A polynomial in the base coordinates and one readout variable. Both
the rational numerator and the denominator may depend on the primitive
root. The fixed Sylvester sizes commute with every specialization. -/
def markNorm (n:ℕ) (P A D:R[X]):R[X]:=(P.map C).resultant (numeratorTest A D) n (max A.natDegree D.natDegree)
theorem eval_markNorm (φ:R→+*ℂ) (P A D:R[X]) (t:ℂ):
    (Polynomial.map φ (markNorm n P A D)).eval t=
      (P.map φ).resultant (C t* D.map φ-A.map φ) n (max A.natDegree D.natDegree):=by
  let e:=eval₂RingHom φ t
  rw [Polynomial.eval_map]
  change e (markNorm n P A D)=_
  rw [markNorm,←resultant_map_map]
  have ex:e X=t:=by change eval₂ φ t X=t; exact eval₂_X ..
  have ec:e.comp C=φ:=eval₂RingHom_comp_C ..
  have m (p:R[X]):(p.map C).map e=p.map φ:=by rw [Polynomial.map_map,ec]
  have a:(numeratorTest A D).map e=C t * D.map φ - A.map φ:=by
    unfold numeratorTest; rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,m,m,ex]
  exact congrArg₂ (fun f g:ℂ[X]=>f.resultant g n (max A.natDegree D.natDegree)) (m P) a

theorem root_resultant {z:Fin n→ℂ} (Q:ℂ[X]) (k:ℕ) (h:Q.natDegree≤k):
    (bankPoly z).resultant Q n k=∏i,Q.eval (z i):=by
  have g:=resultant_prod_left Finset.univ (fun i:Fin n=>X-C (z i)) Q k (by simp) h
  simpa [bankPoly,natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C (z i)),natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ h] using g

/-- Exact multiplicity of all marked scalar values on one complete
primitive-root fibre. Repeated readout values are retained rather than
silently collapsed by a square-free eliminant. -/
theorem markNorm_factor (φ:R→+*ℂ) (P A D:R[X]) (z:Fin n→ℂ) (baselead:ℂ)
    (eq:P.map φ=C baselead*bankPoly z) (live:∀i,(D.map φ).eval (z i)≠0):
    (markNorm n P A D).map φ=
    C (baselead^(max A.natDegree D.natDegree) * ∏i,(D.map φ).eval (z i)) *
       bankPoly (fun i=>(A.map φ).eval (z i)/(D.map φ).eval (z i)):=by
  apply Polynomial.funext;intro t
  rw [eval_markNorm,eq,resultant_C_mul_left,root_resultant]
  · simp only [eval_mul,eval_C,bankPoly,eval_prod,eval_sub,eval_X,eval_C]
    rw [mul_assoc,←Finset.prod_mul_distrib]
    apply congrArg (fun x=>baselead^(max A.natDegree D.natDegree)*x)
    apply Finset.prod_congr rfl;intro i _
    field_simp [live i]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le ..).trans ((natDegree_map_le ..).trans (le_max_right ..))
  exact (natDegree_map_le ..).trans (le_max_left ..)
end EAC.ResultI.StrictCone.Newton16
end
