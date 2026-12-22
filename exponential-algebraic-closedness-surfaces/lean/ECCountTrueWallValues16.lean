module
public import ECCountPhysicalValue16
public import ECCountFastCoefficientRead16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Leaf16.Spread
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem regular_clock_eq (A:Rows k n)(B:DifferentialLeaf (OldRing q A))(e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A)
    (comm:∀a:OldRing q A,e (fracIn a)=a.val)(f:LaurentOver (OldRing q A) m):
    clockMap (leafChange B e (mapAlgHom (RowZ m) (OldRing q A).val f))=integralClock B f:=by
  rw [leafChange_regular A B e comm]
  apply AddMonoidAlgebra.coeff_injective;apply Finsupp.ext;intro a;rfl
theorem source_pair_values (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(E:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:E*A+D*C=1)(B:DifferentialLeaf (OldRing q A))(e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A)
    (comm:∀a:OldRing q A,e (fracIn a)=a.val)(g:LaurentOver (baseRing q A) m)(p:MvPolynomial (Coord n) ℂ):
    let z:=fun i=>rowSlot q A (C i)
    let G:=clockMap (leafChange B e (includeCoeffs q A m g))
    let H:=clockMap (leafChange B e (aeval (inverseCoordinates q A E D) p))
    ∃d:Polynomial (OldRing q A),d≠0 ∧∀(a:OldArc (addRead q A) (mulRead q A))(s:ℂ)(v:Vec n),a.poly d s≠0→
      (∀i,a.η s (oldSlot q A (.inl i))=EAC.joint A (graph v) i)→(∀j,a.η s (z j)=lin (C j) v)→
      OldArc.valF B z G a s=physicalCut A C g (graph v) ∧ OldArc.valF B z H a s=eval (coords (graph v)) p:=by
  intro z G H
  let fg:=regularFast q A g;let fh:=regularGuard q A E D p
  have ge:G=integralClock B fg:=by dsimp only [G];rw [←regularFast_generic A g];exact regular_clock_eq A B e comm _
  have he:H=integralClock B fh:=by dsimp only [H];rw [←regularGuard_generic A E D p];exact regular_clock_eq A B e comm _
  obtain ⟨d,dn,gd⟩:=actual_integral_read A C B fg
  obtain ⟨l,ln,lh⟩:=actual_integral_read A C B fh
  refine ⟨d*l,mul_ne_zero dn ln,?_⟩
  intro a s v live slots rows
  let ψ:=Polynomial.eval₂RingHom (a.η s).toRingHom a.clock
  have nd:ψ (d*l)≠0:=live
  rw [map_mul,mul_ne_zero_iff] at nd
  rw [ge,he,gd a s v nd.1 rows,lh a s v nd.2 rows]
  exact ⟨regularFast_read A C g (graph v) (expo_torus v) _ slots,regularGuard_read hq hc A E C D split p (graph v) (expo_torus v) _ (fun i=>slots (.inl i)) (fun i=>slots (.inr i))⟩
end EAC.ResultI.Weighted15.Block16
end
