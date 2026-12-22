module
public import ECCountSourcedUnmasked16
public import ECCountSourcedContact16
public import ECCountWeightedTarget16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Metric Real MeasureTheory Matrix
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
open Count.HP.Path
/-- A counterexample to the original EAC statement forces a genuine printed, on-base
two-scale contact where no arbitrarily small box has positive unmasked tested mass. -/
theorem failure_of_unmasked_mass (h:¬Target):
    ∃(n:ℕ)(V:Set (Point n))(sf:Surface V)(w:WeightedContact V),0<n ∧ Strict V ∧ w.onBase ∧
    ∃(K:Type)(_:Field K)(_:Algebra ℂ K)(q:(Point n→ℂ)→ₐ[ℂ]K)(hq:Generic V q)(k b:ℕ)(η:(Fin k⊕Fin b)≃Fin n),
    let e:=leftPick η;let g:=rightPick η;let A:=selectRows e*w.U;let C:=selectRows g*w.U
    Set.range e=w.slow ∧0<k ∧ k<n ∧ AtLeast V (EAC.joint A) (k+1) ∧(¬AtLeast V (EAC.joint A) (k+2)) ∧
    ∃(F:LaurentRing (slowField q (noneRows n)) k)(G:LaurentRing (slowField q A) b)
      (L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(M:PhysicalGenerator hq sf.1.1 A C G),
    Prime F ∧ Prime G ∧(∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T) ∧ (∀T,relativeEval hq sf.1.1 A C T=0↔G∣T) ∧
    (∀p:Point n,Torus p.2→blockRead w.P (pairMap w.U p)=physicalCut (noneRows n) A L.eqn p) ∧
    (∀p:Point n,Torus p.2→blockRead w.Q (pairMap w.U p)=physicalCut A C M.eqn p) ∧
    Set.range w.P.row=extendRow e '' (↑L.eqn.coeff.support:Set (Row k)) ∧ Set.range w.Q.row=extendRow g '' (↑M.eqn.coeff.support:Set (Row b)) ∧
    ∃v∈w.box,CodedPuncturedAt (jointPhysical w) (Freeze15.center v) ∧∃r:ℝ,0<r∧
    ∀s:ℝ,0<s→s≤r→¬positiveMass w v A C L.eqn M.eqn s:=by
  obtain ⟨n,np,V,R,f,sf,st,req,principal,_,no,_⟩:=native_weighted_obstruction h
  obtain ⟨W,M,ordinary⟩:=StrictCone.OrdLift16.actual_ordinary_windows sf st req principal
  obtain ⟨X,ic⟩:=StrictInitial.initial_exists sf st
  rcases with_generic sf.1.2.1 (fun _ _ _ _ _ hq=>
    BiProjective16.sourced_original_selector_weighted hq sf st M principal ic) with ft|⟨w,wb,orig⟩
  · obtain ⟨win⟩:=ordinary X ic ft
    exact (no (win.lift (.of_forall (Normal14.window_regular sf.1.1 sf.1.2.1 (Normal14.regular_open sf.1.1 sf.1.2.1 sf.2.1) win)))).elim
  · obtain ⟨K,_,_,q,hq,k,b,η,bank⟩:=sourced_unmasked_caller sf st w wb orig
    dsimp only at bank
    obtain ⟨es,kp,kn,lo,hi,F,G,L,M,pf,pg,kf,kg,rf,rg,suppF,suppG,serve⟩:=bank
    obtain ⟨u,uu⟩:=w.realInput
    have cp:∃ᶠ v in 𝓝 u,CodedPuncturedAt (fun z=>w.s (unpack z)) (Freeze15.center v) ∧
        CodedPuncturedAt (jointPhysical w) (Freeze15.center v):=by
      have near:=physical_code_near sf w wb u (w.inside u uu); exact near.self_of_nhds
    obtain ⟨v,⟨_,code⟩,vc⟩:=(cp.and_eventually (w.openBox.mem_nhds uu)).exists
    obtain ⟨r,rp,finish⟩:=serve v (w.inside v vc) code
    exact ⟨n,V,sf,w,np,st,wb,K,inferInstance,inferInstance,q,hq,k,b,η,es,kp,kn,lo,hi,F,G,L,M,pf,pg,kf,kg,rf,rg,
     suppF,suppG,v,vc,code,r,rp,fun s sp sr p=>no (finish s sp sr p)⟩
end EAC.ResultI.Weighted15.Divisor16
end
