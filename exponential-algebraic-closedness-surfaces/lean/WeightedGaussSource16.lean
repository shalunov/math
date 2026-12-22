module
public import WeightedScaledComponent16
public import WeightedActiveSource16
public import WeightedProjectedEdges16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Cardinal MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ} {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
variable {E L F:Type} [Field E] [Algebra ℂ E] [Field L] [Algebra ℂ L] [Field F] [CharZero F] [Algebra ℂ F]
theorem normalized_gauss_contact {V:Set (Point n)}(U H:Rows n n)(right:U*H=1)(left:H*U=1)
    (slow:Set (Fin n))(proper:slow≠Set.univ)(inh:slow.Nonempty)(a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(B:BlockEquation (pairMap U '' V) slowᶜ slow)
    [Nonempty (Fin P.m)] [Nonempty (Fin B.m)] {m k:ℕ} (e:Fin m↪Fin n)(g:Fin k↪Fin n)
    (aSlow:∀j,e j∈slow)(bFast:∀j,g j∉slow)
    (sa:∀j,Supported (range e) (P.row j))(sb:∀j,Supported (range g) (B.row j))
    (sp:fullSupport (supportRows e P.row))(sq:fullSupport (supportRows g B.row))
    (θ:A→ₐ[ℂ]F) (t:A)(c:Fin n→A)
    (q:Ideal A)[q.IsPrime][IsDiscreteValuationRing (Localization.AtPrime q)](eq:RingHom.ker θ.toRingHom=q)
    (ord:Irreducible (algebraMap A (Localization.AtPrime q) t))(mn:q∈(Ideal.span {t}).minimalPrimes)
    (upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤3)
    (coeff:Fin n→L)(j:Polynomial L→ₐ[ℂ]F)(inj:Function.Injective j)
    (val:∀i,θ (c i)=j (Polynomial.C (coeff i)*Polynomial.X^(if i∈slow then a else b)))
    (xs:∃i,Transcendental ℂ (θ (c (e i))))(ys:∃i,Transcendental ℂ (θ (c (g i))))
    (rank:(2:Cardinal)≤trdeg ℂ (adjoin ℂ (range ((θ∘c)∘e)∪range ((θ∘c)∘g))))
    (f:Polynomial (CoordRing (addClosure V))→ₐ[ℂ]E)(fi:Function.Injective f)
    (α:ScaledChart ℂ (f∘physicalCoordinates (addClosure V) U (fun k=>if k∈slow then a else b))→ₐ[ℂ]A)
    (integ:α.toRingHom.IsIntegral)(gen:∀j,α (chartGen _ j)=j.elim t c):
    ∃h:WeightedContact V,h.onBase:=by
  subst q
  let q:=RingHom.ker θ.toRingHom
  let w:=fun k=>if k∈slow then a else b
  let p:=supportRows e P.row;let v:=supportRows g B.row
  let tV:=f∘physicalCoordinates (addClosure V) U w
  have pr:=integral_component_prime q c (integral_scaled_component q tV α integ t c (mn.1.2 (Ideal.mem_span_singleton_self _)) gen)
  have act:=gauss_component_action θ c w coeff j inj val pr
  obtain ⟨s,u,ind⟩:=independent_exposed_rows p v ((θ∘c)∘e) ((θ∘c)∘g) sp sq xs ys rank
  have dom:=projected_edges θ rfl c e p g v s u ind
  rw [blockRow_eq_rows e rfl P.row sa,blockRow_eq_rows g rfl B.row sb] at dom
  exact physical_active_on_base U H right left slow proper inh a b ap gap P B q t c ord mn upper pr act e g aSlow bFast sa sb _ _ _ _ s.property u.property dom f fi α gen
end EAC.ResultI.Weighted15.Fan
end
