module
public import ECCountNestedGuard16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m r:ℕ} {V W:Set (Point n)} {R:Point n→Prop} {X:Set (Vec n)}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_certificate (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (U H:Rows n n)(rt:U*H=1)(lt:H*U=1)(η:(Fin k⊕Fin m)≃Fin n)
    (kp:0<k)(kn:k<n)(b:Fin r↪Fin k)
    (fd:DefRows W X (selectRows (b.trans (leftPick η))*U))
    (minim:∀i,i<r→∀C:Rows i n,¬DefRows W X C){f:(Coord n→ℂ)→ℂ}(hp:Principal V R f):
    let s:=leftPick η;let g:=rightPick η;let A:=selectRows s*U;let C:=selectRows g*U
    ∃F:LaurentRing (slowField q (noneRows n)) r,Prime F ∧FullQ (supportDirections F) ∧
    ∃G:LaurentRing (slowField q A) m,Prime G ∧FullQ (supportDirections G) ∧
    ∃P:PhysicalGenerator hq sf.1.1 (noneRows n) A (inflate b F),∃Q:PhysicalGenerator hq sf.1.1 A C G,
    ∃h:(Coord n→ℂ)→ℂ,Poly h ∧(∃v∈V,h (coords v)≠0) ∧
    (∀p:Point n,Torus p.2→(h (coords p)≠0↔P.live p ∧Q.live p ∧f (coords p)≠0)) ∧
    ∀x:Vec n,x∈addClosure V→P.vanishes (graph x)→Q.vanishes (graph x)→
      h (coords (graph x))≠0→graph x∈V ∧R (graph x):=by
  intro s g A C
  obtain ⟨_,_,F,pf,sf',_,pd,_,_,G,pg,qd,sg,_,_⟩:=original_tower_open hq sf st M U H rt lt η kp kn b fd minim
  obtain ⟨P⟩:=PhysicalGenerator.exists_of_defined pd
  obtain ⟨Q⟩:=PhysicalGenerator.exists_of_defined qd
  refine ⟨F,pf,sf',G,pg,sg,P,Q,?_⟩
  exact nested_guard hq sf.1.1 sf.1.2.1 A _ C _ (in_split U H lt η) P Q hp
end EAC.ResultI.Weighted15.Block16
end
