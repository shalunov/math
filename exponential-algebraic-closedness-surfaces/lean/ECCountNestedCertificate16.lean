module
public import ECCountPhysicalCut16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

structure PhysicalGenerator (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)
    (F:LaurentRing (slowField q A) m) where
  eqn:LaurentOver (baseRing q A) m
  mul:baseRing q A
  guard:baseRing q A
  mul_ne:mul≠0
  guard_ne:guard≠0
  numerator:includeCoeffs q A m eqn=single 0 (algebraMap _ (slowField q A) mul)*F
  away:∀φ:baseRing q A→ₐ[ℂ]ℂ,φ guard≠0 →
    (fiberIdeal hq hc A C).map (mapRingHom _ φ.toRingHom)=Ideal.span {mapRingHom _ φ.toRingHom eqn} ∧
    (mapRingHom _ φ.toRingHom eqn).coeff.support=F.coeff.support
theorem PhysicalGenerator.exists_of_defined {hq:Generic V q}{hc:ClosedG V}{A:Rows k n}{C:Rows m n}
    {F:LaurentRing (slowField q A) m}(d:DefinedAway hq hc A C F):Nonempty (PhysicalGenerator hq hc A C F):=by
  obtain ⟨f,c,b,nc,nb,e,good⟩:=d
  exact ⟨⟨f,c,b,nc,nb,e,fun φ=>good ℂ φ.toRingHom⟩⟩
namespace PhysicalGenerator
variable {hq:Generic V q}{hc:ClosedG V}{A:Rows k n}{C:Rows m n}{F:LaurentRing (slowField q A) m}
def live (D:PhysicalGenerator hq hc A C F)(p:Point n):Prop:=eval (EAC.joint A p) (slotPoly A D.guard)≠0
def vanishes (D:PhysicalGenerator hq hc A C F)(p:Point n):Prop:=physicalCut A C D.eqn p=0
theorem regular_guard (D:PhysicalGenerator hq hc A C F):∃p∈V,D.live p:=physical_nonzero hq hc A D.guard D.guard_ne
theorem cut_on_place (D:PhysicalGenerator hq hc A C F)(φ:baseRing q A→ₐ[ℂ]ℂ)(p:Point n)(tor:Torus p.2)
    (read:∀i,φ (ringSlot q A i)=EAC.joint A p i)(l:D.live p)(z:D.vanishes p):
    (fiberIdeal hq hc A C).map (mapRingHom _ φ.toRingHom)=Ideal.span {mapRingHom _ φ.toRingHom D.eqn} ∧
    targetMap A φ (monMap C p.2) (mon_torus C tor) D.eqn=0:=by
  have ne:φ D.guard≠0:=by rwa [←slotPoly_read A φ p read]
  exact ⟨(D.away φ ne).1,(physicalCut_read A C D.eqn φ p tor read).trans z⟩
end PhysicalGenerator

/-- Two actual roots of the two original kernel generators, restricted only by
two genuine principal guards, lift to a point of the original closed variety.
This also works at singular or multiple roots. -/
theorem nested_member (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:B*A+D*C=1){F:LaurentRing (slowField q (noneRows n)) k}{G:LaurentRing (slowField q A) m}
    (P:PhysicalGenerator hq hc (noneRows n) A F)(Q:PhysicalGenerator hq hc A C G)
    (p:Point n)(add:p.1∈addClosure V)(tor:Torus p.2)
    (pl:P.live p)(pv:P.vanishes p)(ql:Q.live p)(qv:Q.vanishes p):p∈V:=by
  obtain ⟨φ,old⟩:=additive_place hq p.1 add
  have agree(i):φ (ringSlot q _ i)=EAC.joint (noneRows n) p i:=by rcases i with i|i;exact old i;exact i.elim0
  obtain ⟨ip,rp⟩:=P.cut_on_place φ p tor agree pl pv
  obtain ⟨ψ,x,y⟩:=place_after_slow hq hc A φ (monMap A p.2) (mon_torus A tor) P.eqn ip rp
  have xx(i):ψ (ringSlot q A (.inl i))=p.1 i:=(x i).trans (old i)
  have same(i):ψ (ringSlot q A i)=EAC.joint A p i:=by rcases i with i|j;exact xx i;exact y j
  obtain ⟨iq,rq⟩:=Q.cut_on_place ψ p tor same ql qv
  exact original_after_fast hq hc A B C D split p tor ψ xx y Q.eqn iq rq

theorem nested_graph_serves (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:B*A+D*C=1){F:LaurentRing (slowField q (noneRows n)) k}{G:LaurentRing (slowField q A) m}
    (P:PhysicalGenerator hq hc (noneRows n) A F)(Q:PhysicalGenerator hq hc A C G)
    {R:Point n→Prop}{f:(Coord n→ℂ)→ℂ}(hp:Principal V R f)
    (x:Vec n)(add:x∈addClosure V)(pl:P.live (graph x))(pv:P.vanishes (graph x))
    (ql:Q.live (graph x))(qv:Q.vanishes (graph x))(exc:f (coords (graph x))≠0):Served V R:=by
  have mem:=nested_member hq hc A B C D split P Q (graph x) add (expo_torus x) pl pv ql qv
  exact ⟨x,mem,hp.2.2 _ mem exc⟩
end EAC.ResultI.Weighted15.Block16
end


