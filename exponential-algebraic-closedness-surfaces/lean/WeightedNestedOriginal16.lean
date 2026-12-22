module
public import WeightedNestedTower16
public import WeightedNestedFiber16
@[expose] public section
noncomputable section
open Set Matrix Algebra Cardinal AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m r:ℕ} {V W:Set (Point n)} {R:Point n→Prop} {X:Set (Vec n)}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_tower_open (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (U H:Rows n n)(rt:U*H=1)(lt:H*U=1)(η:(Fin k⊕Fin m)≃Fin n)
    (kp:0<k)(kn:k<n)(b:Fin r↪Fin k)
    (fd:DefRows W X (selectRows (b.trans (leftPick η))*U))
    (minim:∀i,i<r→∀C:Rows i n,¬DefRows W X C):
    let s:=leftPick η;let g:=rightPick η;let A:=selectRows s*U;let e:=b.trans s;let C:=selectRows g*U
    AtLeast V (EAC.joint A) (k+1) ∧ ¬AtLeast V (EAC.joint A) (k+2) ∧
    ∃F:LaurentRing (slowField q (noneRows n)) r,Prime F ∧ FullQ (supportDirections F) ∧
    Prime (inflate b F) ∧ DefinedAway hq sf.1.1 (noneRows n) A (inflate b F) ∧ (∀G,relativeEval hq sf.1.1 (noneRows n) A G=0 ↔ inflate b F∣G) ∧
    (∃Fs:LaurentRing (slowField q (selectRows (emptySlot n)*U)) r,
      HEq Fs F ∧ Nonempty (DisplayUnder V q U (emptySlot n) (selectRows e) (range s) Fs)) ∧
    ∃Q:LaurentRing (slowField q A) m,Prime Q ∧ DefinedAway hq sf.1.1 A C Q ∧ FullQ (supportDirections Q) ∧
    (∀G,relativeEval hq sf.1.1 A C G=0 ↔ Q∣G) ∧
    Nonempty (DisplayUnder V q U s (selectRows g) (range s)ᶜ Q):=by
  intro s g A e C
  obtain ⟨lo,hi,F,pf,sp,pi,gen,display,Q,pq,sq,eq,dq⟩:=original_tower hq sf st M U H rt lt η kp kn b fd minim
  exact ⟨lo,hi,F,pf,sp,pi,fiber_on_principal hq sf.1.1 (noneRows n) A _ gen,gen,display,Q,pq,
    fiber_on_principal hq sf.1.1 A C Q eq,sq,eq,dq⟩
end EAC.ResultI.Weighted15.Block16
end
