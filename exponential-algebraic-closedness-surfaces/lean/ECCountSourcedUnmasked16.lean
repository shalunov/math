module
public import ECCountUnmaskedKept16
public import ECCountPrintedNewtonHeight16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Metric Real MeasureTheory Matrix
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k b:ℕ}{V:Set (Point n)}{req:Point n→Prop}
theorem sourced_unmasked_caller (sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (src:SourcedPair V req w.U w.P w.Q):
    ∃(K:Type)(_:Field K)(_:Algebra ℂ K)(q:(Point n→ℂ)→ₐ[ℂ]K)(hq:Generic V q)(k b:ℕ)(η:(Fin k⊕Fin b)≃Fin n),
    let e:=leftPick η;let g:=rightPick η;let A:=selectRows e*w.U;let C:=selectRows g*w.U
    Set.range e=w.slow ∧0<k ∧ k<n ∧ AtLeast V (EAC.joint A) (k+1) ∧(¬AtLeast V (EAC.joint A) (k+2)) ∧
    ∃(F:LaurentRing (slowField q (noneRows n)) k)(G:LaurentRing (slowField q A) b)
      (L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(M:PhysicalGenerator hq sf.1.1 A C G),
    Prime F ∧ Prime G ∧(∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T) ∧ (∀T,relativeEval hq sf.1.1 A C T=0↔G∣T) ∧
    (∀p:Point n,Torus p.2→blockRead w.P (pairMap w.U p)=physicalCut (noneRows n) A L.eqn p) ∧
    (∀p:Point n,Torus p.2→blockRead w.Q (pairMap w.U p)=physicalCut A C M.eqn p) ∧
    Set.range w.P.row=extendRow e '' (↑L.eqn.coeff.support:Set (Row k)) ∧ Set.range w.Q.row=extendRow g '' (↑M.eqn.coeff.support:Set (Row b)) ∧
    ∀v:Fin 2→ℝ,imagCenter v∈w.O→CodedPuncturedAt (jointPhysical w) (Freeze15.center v)→∃r:ℝ,0<r ∧
    ∀s:ℝ,0<s→s≤r→positiveMass w v A C L.eqn M.eqn s→Served V req:=by
  obtain ⟨K,_,_,q,hq,k,b,η,src'⟩:=sourced_current_caller sf st w wb src
  dsimp only at src'
  obtain ⟨es,kp,kn,lo,hi,F,G,L,M,pf,pg,kf,kg,rf,rg,serve⟩:=src'
  let A:=selectRows (leftPick η)*w.U
  let C:=selectRows (rightPick η)*w.U
  obtain ⟨ai,sat,ab,_,ord⟩:=original_frame_rows w η es
  have hf:relativeEval hq sf.1.1 (noneRows n) A F=0:=(kf F).2 dvd_rfl
  have hg:relativeEval hq sf.1.1 A C G=0:=(kg G).2 dvd_rfl
  have slow:=original_slow_rows sf.1.1 hq w (leftPick η) es F hf L rf
  have fast:=original_fast_rows sf.1.1 hq w η es G hg M rg
  refine ⟨K,inferInstance,inferInstance,q,hq,k,b,η,es,kp,kn,lo,hi,F,G,L,M,pf,pg,kf,kg,rf,rg,slow,fast,?_⟩
  intro v vi code
  obtain ⟨u,up,use⟩:=serve v vi code
  obtain ⟨z,zp,old⟩:=AffineSlice.original_firstControl hq sf w wb v vi code A ai ord L pf kf
  obtain ⟨u',un,uh⟩:=(show w.Q.row w.l ∈ extendRow (rightPick η) '' (↑M.eqn.coeff.support:Set (Row b)) from fast ▸ Set.mem_range_self w.l)
  have ne:M.eqn.coeff.support.Nonempty:=⟨u',un⟩
  obtain ⟨r,rp,mask⟩:=unmasked_kept hq sf st w wb v vi code A C ai sat kp kn lo hi ord L pf kf M.eqn ne ab
  refine ⟨min u (min z r),lt_min up (lt_min zp rp),?_⟩
  intro s sp sr pos;rw [le_min_iff,le_min_iff] at sr
  exact use s sp sr.1 (old s sp sr.2.1) (mask s sp sr.2.2 pos)
end EAC.ResultI.Weighted15.Divisor16
end
