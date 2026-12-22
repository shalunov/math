module
public import ECCountPrintedBlocks16
public import ECCountServedFromCounts16
@[expose] public section
noncomputable section
open Set Algebra Matrix AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type}[Field K][Algebra ℂ K]{n k m r:ℕ}{V W:Set (Point n)}{R:Point n→Prop}{X:Set (Vec n)}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
def GuardedPair (V:Set (Point n))(R:Point n→Prop)(U:Rows n n){s t u v:Set (Fin n)}
    (P:BlockEquation (pairMap U '' V) s t)(Q:BlockEquation (pairMap U '' V) u v):Prop:=
    ∃h:(Coord n→ℂ)→ℂ,Poly h ∧ (∃p∈V,h (coords p)≠0) ∧
    ∀x:Vec n,x∈addClosure V→blockRead P (pairMap U (graph x))=0→blockRead Q (pairMap U (graph x))=0→
      h (coords (graph x))≠0→graph x∈V ∧R (graph x)
def FaithfulContact (V:Set (Point n))(R:Point n→Prop):Prop:=
    ∃h:WeightedContact V,h.onBase ∧GuardedPair V R h.U h.P h.Q

theorem original_printed_pair (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (U H:Rows n n)(rt:U*H=1)(lt:H*U=1)(η:(Fin k⊕Fin m)≃Fin n)(kp:0<k)(kn:k<n)(b:Fin r↪Fin k)
    (fd:DefRows W X (selectRows (b.trans (leftPick η))*U))(minim:∀i,i<r→∀C:Rows i n,¬DefRows W X C)
    {f:(Coord n→ℂ)→ℂ}(hp:Principal V R f):
    let s:=leftPick η;let S:=range s;let g:=rightPick η
    ∃P:BlockEquation (pairMap U '' V) S ∅,∃Q:BlockEquation (pairMap U '' V) Sᶜ S,
      CompleteBlock P (b.trans s) ∧CompleteBlock Q g ∧GuardedPair V R U P Q:=by
  intro s S g
  let A:=selectRows s*U;let C:=selectRows g*U
  obtain ⟨_,_,F,pf,fs,pi,dp,kp',_,G,pg,dq,gs,kg,_⟩:=original_tower_open hq sf st M U H rt lt η kp kn b fd minim
  obtain ⟨P⟩:=PhysicalGenerator.exists_of_defined dp
  obtain ⟨Q⟩:=PhysicalGenerator.exists_of_defined dq
  obtain ⟨Z,cz,ez⟩:=printed_slow hq sf.1.1 U H rt lt s b (noneRows n) (Subsingleton.elim _ _) S ∅ rfl (empty_slot n) F pf.ne_zero fs ((kp' _).mpr (dvd_refl _)) P
  obtain ⟨T,ct,et⟩:=printed_fast hq sf.1.1 U H rt lt s g (right_comp η) G pg.ne_zero gs ((kg _).mpr (dvd_refl _)) Q
  obtain ⟨h,ph,nz,_,read⟩:=nested_guard hq sf.1.1 sf.1.2.1 A _ C _ (in_split U H lt η) P Q hp
  refine ⟨Z,T,cz,ct,h,ph,nz,?_⟩
  intro x xb zr tr hn
  exact read x xb ((ez (graph x) (expo_torus x)).symm.trans zr) ((et (graph x) (expo_torus x)).symm.trans tr) hn

theorem faithful_packing {h:WeightedContact V}
    (hg:GuardedPair V R h.U h.P h.Q)
    (count:∀f:(Coord n→ℂ)→ℂ, Poly f →(∃p∈V,f (coords p)≠0)→
      CountEvidence V (fun p=>blockRead h.P (pairMap h.U p)=0) (fun p=>blockRead h.Q (pairMap h.U p)=0) f):Served V R:=by
  obtain ⟨f,pf,nf,read⟩:=hg
  obtain ⟨I,ms,μ,mass,resid,N,B,bank,gap⟩:=count f pf nf
  exact packing_serves μ mass resid N B f (fun p=>blockRead h.P (pairMap h.U p)=0) (fun p=>blockRead h.Q (pairMap h.U p)=0) read bank gap
end EAC.ResultI.Weighted15.Block16
end

