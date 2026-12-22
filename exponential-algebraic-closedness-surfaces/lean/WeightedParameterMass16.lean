module
public import WeightedFullClockBound16
public import WeightedParameterRead16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Block16
variable {n:ℕ}{V:Set (Point n)}
theorem family_pitch_mass (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∀{u b:ℕ}(H:Rows b n)(L:ℕ),
    (∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)→∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀(F G:MvPolynomial (Vars u 3 n b) ℂ),∃B:ℕ,∀θ:Vec u,∀{t:ℂ},t≠0→‖t‖≤1→∀y:Vec 2,(t,y)∈U→
    let f:=flatFamily (jointPhysical w) H F θ t;let g:=flatFamily (jointPhysical w) H G θ t
    ∀S:Finset Plane,(∀x∈S,vecClock (t,x)∈O ∧(t,pairVec x)∈U∧dist (pairVec x) y≤ε*‖t‖^L ∧f x=0∧¬f=ᶠ[𝓝 x]0)→
    ∑x∈S,fullMass f g x≤B:=by
  obtain ⟨A,ac,hit⟩:=code
  obtain ⟨O,sub,oo,ctr⟩:=_root_.mem_nhds_iff.mp hit
  refine ⟨O,oo.mem_nhds ctr,oo,?_⟩;intro u b H L ord
  let c:=baseSlot u b
  let a:=expoSlot u b
  obtain ⟨ε,ep,U,un,op,cap'⟩:=guarded_pitch w _ inside H L ord c
  obtain ⟨W,win,wo,wb⟩:=_root_.mem_nhds_iff.mp ((w.hol (imagCenter v) inside).eventually_analyticAt)
  refine ⟨ε,ep,U∩W,inter_mem un (wo.mem_nhds wb),op.inter wo,?_⟩;intro F G
  obtain ⟨B,bound⟩:=chart_full_orders A ac _ (O∩{z|z 0≠0}) (fun z hz=>sub hz.1 hz.2) H c a (heldParameter F) (heldParameter G)
  refine ⟨B,?_⟩;intro θ t tn ts y yu f g S h
  let z:=restored w t y;let q:=slots θ H z
  have ff:fiberValue (jointPhysical w) H c a q t (heldParameter F)=f:=reanchor_family _ _ _ _ _ _
  have gg:fiberValue (jointPhysical w) H c a q t (heldParameter G)=g:=reanchor_family _ _ _ _ _ _
  have get:=bound t q S Subtype.val Subtype.val_injective (fun j=>inter_mem (oo.mem_nhds (h j j.property).1)
      (((continuous_apply (0:Fin 3)).isOpen_preimage _ isOpen_ne).mem_nhds (show vecClock (t,j.val) 0≠0 from tn))) (fun j=>?_) (fun j=>?_)
      (fun j=>ff ▸ (h j j.property).2.2.2.1) (fun j=>ff ▸ (h j j.property).2.2.2.2)
  · simpa only [ff,gg,Finset.sum_coe_sort] using get
  · rw [clock_cons];exact cap' t _ y (h j j.property).2.1.1 yu.1 tn ts (h j j.property).2.2.1 q (slots_base θ H z)
  · apply joint_hol w _ tn;rw [clock_cons];simpa only [unpack,Fin.cons_zero,Fin.cons_succ] using (show AnalyticAt ℂ w.s (t,pairVec j.val) from win (h j j.property).2.1.2)
end EAC.ResultI.Weighted15.Divisor16
end

