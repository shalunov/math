module
public import ECCountOriginalClockGuard16
public import RelativeOriginalSupport14
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type}[Field K][Algebra ℂ K]{n k m r:ℕ}{V W:Set (Point n)}{R:Point n→Prop}{X:Set (Vec n)}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
def SourcedPair (V:Set (Point n))(R:Point n→Prop)(U:Rows n n){S:Set (Fin n)}
    (P:BlockEquation (pairMap U '' V) S ∅)(Q:BlockEquation (pairMap U '' V) Sᶜ S):Prop:=
 GuardedPair V R U P Q ∧
 ∃(K:Type)(_:Field K)(_:Algebra ℂ K)(q:(Point n→ℂ)→ₐ[ℂ]K)(hq:Generic V q)(hc:ClosedG V)
    (k m:ℕ)(η:(Fin k⊕Fin m)≃Fin n)(H:Rows n n),
    (let s:=leftPick η;let g:=rightPick η;let A:=selectRows s*U;let C:=selectRows g*U
     range s=S ∧ U*H=1 ∧ H*U=1 ∧ 0<k ∧ k<n ∧ AtLeast V (EAC.joint A) (k+1) ∧ ¬AtLeast V (EAC.joint A) (k+2) ∧
     ∃F:LaurentRing (slowField q (noneRows n)) k,∃G:LaurentRing (slowField q A) m,
     Prime F ∧ Prime G ∧ (∀T,relativeEval hq hc (noneRows n) A T=0 ↔ F∣T) ∧ (∀T,relativeEval hq hc A C T=0 ↔ G∣T) ∧
     ∃L:PhysicalGenerator hq hc (noneRows n) A F,∃J:PhysicalGenerator hq hc A C G,
     (∀p:Point n,Torus p.2→blockRead P (pairMap U p)=physicalCut (noneRows n) A L.eqn p) ∧
     (∀p:Point n,Torus p.2→blockRead Q (pairMap U p)=physicalCut A C J.eqn p))
def SourcedContact (V:Set (Point n))(R:Point n→Prop):Prop:=∃w:WeightedContact V,w.onBase ∧ SourcedPair V R w.U w.P w.Q
theorem sourced_printed_pair (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (U H:Rows n n)(rt:U*H=1)(lt:H*U=1)(η:(Fin k⊕Fin m)≃Fin n)(kp:0<k)(kn:k<n)(b:Fin r↪Fin k)
    (fd:DefRows W X (selectRows (b.trans (leftPick η))*U))(minim:∀i,i<r→∀C:Rows i n,¬DefRows W X C)
    {f:(Coord n→ℂ)→ℂ}(hp:Principal V R f):
    let s:=leftPick η;let S:=range s;let g:=rightPick η
    ∃P:BlockEquation (pairMap U '' V) S ∅,∃Q:BlockEquation (pairMap U '' V) Sᶜ S,
      CompleteBlock P (b.trans s) ∧CompleteBlock Q g ∧SourcedPair V R U P Q:=by
  intro s S g
  let A:=selectRows s*U;let C:=selectRows g*U
  obtain ⟨lo,hi,F,pf,fs,pi,dp,kp',_,G,pg,dq,gs,kg,_⟩:=original_tower_open hq sf st M U H rt lt η kp kn b fd minim
  obtain ⟨P⟩:=PhysicalGenerator.exists_of_defined dp
  obtain ⟨Q⟩:=PhysicalGenerator.exists_of_defined dq
  obtain ⟨Z,cz,ez⟩:=printed_slow hq sf.1.1 U H rt lt s b (noneRows n) (Subsingleton.elim _ _) S ∅ rfl (empty_slot n) F pf.ne_zero fs ((kp' _).mpr (dvd_refl _)) P
  obtain ⟨T,ct,et⟩:=printed_fast hq sf.1.1 U H rt lt s g (right_comp η) G pg.ne_zero gs ((kg _).mpr (dvd_refl _)) Q
  obtain ⟨h,ph,nz,_,read⟩:=nested_guard hq sf.1.1 sf.1.2.1 A _ C _ (in_split U H lt η) P Q hp
  refine ⟨Z,T,cz,ct,⟨h,ph,nz,?_⟩,K,inferInstance,inferInstance,q,hq,sf.1.1,k,m,η,H,rfl,rt,lt,kp,kn,lo,hi,inflate b F,G,pi,pg,kp',kg,P,Q,ez,et⟩
  intro x xb zr tr hn
  exact read x xb ((ez (graph x) (expo_torus x)).symm.trans zr) ((et (graph x) (expo_torus x)).symm.trans tr) hn
end EAC.ResultI.Weighted15.Block16
end
