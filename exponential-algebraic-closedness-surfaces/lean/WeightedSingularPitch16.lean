module
public import WeightedOriginalBranchOrders16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EAC EACJensen16 EACJensen16.Raw16 EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.Count.HP EAC.ResultI.StrictCone.Freeze15
variable {n b p:ℕ}{V:Set (Point n)}
theorem weighted_branch_orders (sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F G:MvPolynomial (Vars p 3 n b) ℂ):
    ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧ ∃B:ℕ,
      ClockOrderBound B (jointPhysical w) H c a F G (O∩{z|z 0≠0}):=by
  filter_upwards [physical_code_near sf w base v inside] with u hu
  apply hu.mono;intro s hs
  obtain ⟨A,ac,hit⟩:=hs.2
  obtain ⟨O,sub,op,ctr⟩:=_root_.mem_nhds_iff.mp hit
  exact ⟨O,op.mem_nhds ctr,op,clock_orders_on_chart A ac _ _ (fun z hz=>sub hz.1 hz.2) H c a F G⟩
def pairVec (x:Plane):Vec 2:=![x.1,x.2]
theorem clock_cons (t:ℂ)(x:Plane):vecClock (t,x)=Fin.cons t (pairVec x):=by funext i;fin_cases i <;> rfl
/-- Every isolated zero on every selected actual normalized branch in a true
pitch-sized ball, including several branches at a singular centre, counts with
its full order. The ONE bound is uniform in the clock, parameters and list. -/
theorem pitch_branch_orders (sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(H:Rows b n)(L:ℕ)(ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)
    (c a:Fin b→Fin p)(F G:MvPolynomial (Vars p 3 n b) ℂ):
    ∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
      ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧ ∃B:ℕ,
      ∀(t:ℂ)(tn:t≠0)(ts:‖t‖≤1)(y:Vec 2),(t,y)∈U→∀(q:Vec p),(∀i,q (c i)=addMap H (restored w t y) i)→
      ∀(J:Type)[Fintype J](x:J→Plane),Injective x→(∀j,vecClock (t,x j)∈O)→
      (∀j,(t,pairVec (x j))∈U)→(∀j,dist (pairVec (x j)) y≤ε*‖t‖^L)→
      let f0:=fiberValue (jointPhysical w) H c a q t F; let g0:=fiberValue (jointPhysical w) H c a q t G
      (∀j,f0 (x j)=0)→(∀j,¬f0=ᶠ[𝓝 (x j)] 0)→
      ∃v:J→Plane,∃nz:∀j,v j≠0,∃A:∀j,DiscAtlas (f0 ∘ framedHomeo (x j) (v j) (nz j)) 0 0,
      ∀(I:Type)[Fintype I](slot:I ↪ Σj, Fin (A j).size)(m:I→ℕ),(∀i,0<m i)→
      (∀i,let j:=(slot i).1;analyticOrderAt (g0 ∘clockChart (A j) (framedHomeo (x j) (v j) (nz j)) (slot i).2) 0=(m i:ℕ∞))→∑i,m i≤B:=by
  obtain ⟨ε,ep,U,un,op,cap'⟩:=guarded_pitch w _ inside H L ord c
  obtain ⟨W,win,wo,wb⟩:=_root_.mem_nhds_iff.mp ((w.hol (imagCenter v) inside).eventually_analyticAt)
  refine ⟨ε,ep,U∩W,inter_mem un (wo.mem_nhds wb),op.inter wo,?_⟩
  filter_upwards [weighted_branch_orders sf w base v inside H c a F G] with u hu
  apply hu.mono;intro s hs
  obtain ⟨O,on',oo,B,est⟩:=hs
  refine ⟨O,on',oo,B,?_⟩
  intro t tn ts y yu q cq J _ x di xo xu xy
  apply est t q J x di
  · intro j;apply inter_mem (oo.mem_nhds (xo j))
    exact ((continuous_apply (0:Fin 3)).isOpen_preimage _ isOpen_ne).mem_nhds (show vecClock (t,x j) 0≠0 from tn)
  · intro j;rw [clock_cons];exact cap' t (pairVec (x j)) y (xu j).1 yu.1 tn ts (xy j) q cq
  · intro j;apply joint_hol w _ tn;rw [clock_cons];simpa only [unpack,Fin.cons_zero,Fin.cons_succ] using (show AnalyticAt ℂ w.s (t,pairVec (x j)) from win (xu j).2)
end EAC.ResultI.Weighted15.Divisor16
end
