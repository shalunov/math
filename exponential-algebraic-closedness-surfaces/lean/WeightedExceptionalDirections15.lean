module
public import WeightedFiniteDirections15
public import WeightedSurfaceDimension15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15
open Return14 Count.HP.Path.Relative.Slab
variable {n:ℕ} {Y S:Set (Vec n)}

theorem cut_surface_rank (prime:ClosedPrime Y) (dim:¬AtLeast Y id 3) (sub:S⊆Y)
    (f:MvPolynomial (Fin n) ℂ) (null:∀z∈S,eval z f=0) (non:∃z∈Y,eval z f≠0) :
    ¬AtLeast S id 2 := by
  classical
  letI : (coordIdeal Y).IsPrime:=coordPrime Y prime
  let J:=coordIdeal Y
  let I:=coordIdeal S
  have li:J≤I:=fun a ha z zs=>ha z (sub zs)
  let π:=Ideal.Quotient.factorₐ ℂ li
  let F:=Ideal.Quotient.mk J f
  have fn:F≠0:=by
    intro h; obtain ⟨z,zy,n⟩:=non; exact n ((show f∈J from Ideal.Quotient.eq_zero_iff_mem.mp h) z zy)
  have zero:π F=0:=Ideal.Quotient.eq_zero_iff_mem.mpr null
  have bd(m:ℕ)(u:Fin m→CoordRing Y)(h:AlgebraicIndependent ℂ u):m≤2:=by
    have b:=h.cardinalMk_le_trdeg.trans (coordinate_degree Y prime (d:=2) dim)
    simpa using b
  rintro ⟨s,hs⟩
  let q:=Ideal.Quotient.mkₐ ℂ I
  let v:Fin 2→MvPolynomial (Fin n) ℂ:=fun i=>X (s i)
  have ind:AlgebraicIndependent ℂ (q ∘ v):=by
    apply algebraicIndependent_iff.mpr
    intro P eq
    have ee:aeval (q∘v)=q.comp (rename s):=by ext i;simp [v]
    rw [ee] at eq
    have mem:rename s P∈I:=Ideal.Quotient.eq_zero_iff_mem.mp eq
    apply MvPolynomial.funext;intro z
    simpa only [map_zero] using hs _ (poly_eval P) (fun x hx=>
      (reindex_C x s P).symm.trans (mem x hx)) z
  have bad:=cut_dimension π (Ideal.Quotient.factor_surjective li) fn zero bd _ ind
  omega

/-- Every invariant proper algebraic subset of an irreducible weighted
surface is a finite union of weighted orbits off the origin. Both the
dimension drop and the orbit conclusion use its actual coordinate ideal. -/
theorem finite_weighted_exception {Y S:Set (Vec n)} (prime:ClosedPrime Y)
    (dim:¬AtLeast Y id 3) (sub:S⊆Y)
    (f:MvPolynomial (Fin n) ℂ) (null:∀z∈S,eval z f=0) (non:∃z∈Y,eval z f≠0)
    (w:Fin n→ℕ) (pos:∀i,0<w i) (act:∀z∈S,∀t:ℂ,t≠0→weightScale w t z∈S) :
    ∃T:Set (Vec n),T.Finite ∧ (∀z∈T,z∈S ∧ z≠0) ∧
      ∀x∈S,x≠0 → ∃z∈T,∃t:ℂ,t≠0 ∧ x=weightScale w t z :=
  finite_weighted_directions w pos act (cut_surface_rank prime dim sub f null non)
end EAC.ResultI.Weighted15
end
