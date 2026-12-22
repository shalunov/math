module
public import ECCountActualBlockRows16
@[expose] public section
noncomputable section
open Set Matrix Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Leaf16.Spread
variable {n:ℕ}{V:Set (Point n)}{R:Point n→Prop}{U:Rows n n}{S:Set (Fin n)}
    {P:BlockEquation (pairMap U '' V) S ∅}{Q:BlockEquation (pairMap U '' V) Sᶜ S}
theorem SourcedPair.clock_bank (h:SourcedPair V R U P Q)(sf:Surface V)(st:Strict V):
 ∃(K:Type)(_:Field K)(_:Algebra ℂ K)(q:(Point n→ℂ)→ₐ[ℂ]K)(hq:Generic V q)
    (k m:ℕ)(η:(Fin k⊕Fin m)≃Fin n)(H:Rows n n),
    let s:=leftPick η;let g:=rightPick η;let A:=selectRows s*U;let C:=selectRows g*U
    let E:=H*(selectRows s)ᵀ;let D:=H*(selectRows g)ᵀ;let z:=fun j=>rowSlot q A (C j)
    range s=S ∧ E*A+D*C=1 ∧∃F:LaurentRing (slowField q (noneRows n)) k,∃G:LaurentRing (slowField q A) m,
    ∃L:PhysicalGenerator hq sf.1.1 (noneRows n) A F,∃T₀:PhysicalGenerator hq sf.1.1 A C G,
    (∀p:Point n,Torus p.2→blockRead P (pairMap U p)=physicalCut (noneRows n) A L.eqn p) ∧
    (∀p:Point n,Torus p.2→blockRead Q (pairMap U p)=physicalCut A C T₀.eqn p) ∧
    ∀{J:Type}[Countable J](cut:J→OldRing q A),(∀i,cut i≠0)→
    ∃B:DifferentialLeaf (OldRing q A),(∀i,B.η 0 (cut i)≠0) ∧PhysicalBank B z ∧
    (∀T':LaurentRing (T B.L) m,T'≠0→∀W:Polynomial (OldRing q A),OldArc.PriorJet (addRead q A) (mulRead q A) B z T' W) ∧
    ∀p:MvPolynomial (Coord n) ℂ,(∃v∈V,eval (coords v) p≠0)→
      ∃e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A,(∀c:OldRing q A,e (fracIn c)=c.val) ∧
      Irreducible (clockMap (leafChange B e (includeCoeffs q A m T₀.eqn))) ∧
      ¬clockMap (leafChange B e (includeCoeffs q A m T₀.eqn))∣clockMap (leafChange B e (aeval (inverseCoordinates q A E D) p)):=by
  obtain ⟨_,K,_,_,q,hq,hc,k,m,η,H,bank⟩:=h
  dsimp only at bank
  obtain ⟨es,rt,lt,kp,kn,lo,hi,F,G,pf,pg,kerF,kerG,L,Z,rl,rz⟩:=bank
  refine ⟨K,inferInstance,inferInstance,q,hq,k,m,η,H,es,in_split U H lt η,F,G,L,Z,rl,rz,?_⟩
  intro J _ cut ne
  obtain ⟨B,ok,active,prior⟩:=rows_bank hq sf st U H rt lt η kp kn lo hi cut ne
  exact ⟨B,ok,active,prior,fun p live=>genuine_clock_pair hq hc _ _ _ _ (in_split U H lt η) Z pg kerG p live B⟩
end EAC.ResultI.Weighted15.Block16
end
