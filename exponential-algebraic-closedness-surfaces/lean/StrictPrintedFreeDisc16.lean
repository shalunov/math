module
public import StrictPrintedMark16
public import StrictOriginalSheetNeighborhood16
public import StrictSlowMinorGraph16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 Phase15 EACJensen16.OldGrowth EACJensen16.Raw16
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_free_disc (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃r>0,∃C≥0,∀t∈ball (0:ℂ) r,t≠0→∀x∈ball (imagCenter v) (r/2),∀j:Fin 2,∀K:ℝ,1≤K→K⁻¹≤r/2→
      let A₀:=scale w.a (t,x);let g:=fixedMark w A (rawSlow A L.eqn) t
      exp (C*A₀)/r≤K→2*exp (C*A₀)/r^2≤K→K⁻¹≤‖fderiv ℂ g x (axis2 j)‖→g x=0→
      (∀z∈ball x K⁻¹,L.live (EAC.graph (restored w t z)))→
      let T:=2*K^2;let O:=ball (0:ℂ) (1/(16*T^3))
      ∃h:ℂ→Vec 2,∃p:OldArc (addRead q A) (mulRead q A),h 0=x ∧ p.clock=t ∧
        Mero.D (p.readM (freePoly w A (other j)))=1 ∧∀s∈O,
        AnalyticAt ℂ h s ∧h s∈ball x T⁻¹ ∧h s (other j)=s+x (other j) ∧ g (h s)=0 ∧dist (h s) x≤(2*T)*‖s‖ ∧
        (∀ᶠy in 𝓝 (h s),g y=0→h (y (other j)-x (other j))=y) ∧
        (∀i,p.η s (oldSlot q A i)=signals (EAC.graph (restored w t (h s))) (labels A i)) ∧
        ∀c:OldRing q A,AnalyticAt ℂ (fun z=>p.η z c) s:=by
  obtain ⟨r₁,r₁p,hbase⟩:=original_sheet_box sf w base v vi
  obtain ⟨C,cp,r₂,r₂p,bound⟩:=ambient_neighborhood w (imagCenter v) vi A ord (rawSlow A L.eqn)
  let r:=min r₁ r₂
  have rp:0<r:=lt_min r₁p r₂p
  refine ⟨r,rp,C,cp,?_⟩
  intro t ht tn x hx j K kp kr A₀ g d1 d2 minor root good T O
  have pos:0<K:=zero_lt_one.trans_le kp
  have tr:1≤T:=kp.trans (by dsimp [T];nlinarith [mul_le_mul_of_nonneg_left kp pos.le])
  have z0:(0:ℂ)∈O:=mem_ball_self (by dsimp [T];positivity)
  have incl:ball x K⁻¹⊆ball (imagCenter v) r:=by
    intro z hz;apply mem_ball.mpr;linarith [mem_ball.mp hz,mem_ball.mp hx,dist_triangle z x (imagCenter v)]
  have dom:ball x T⁻¹⊆ball x K⁻¹:=by apply ball_subset_ball;apply (inv_le_inv₀ (zero_lt_one.trans_le tr) pos).mpr;dsimp [T];nlinarith [mul_le_mul_of_nonneg_left kp pos.le]
  have ds(z)(hz:z∈ball x K⁻¹):AnalyticAt ℂ g z ∧‖fderiv ℂ g z‖≤K ∧‖fderiv ℂ (fderiv ℂ g) z‖≤K:=by
    obtain ⟨an,q,b,c⟩:=bound t (ball_subset_ball (min_le_right ..) ht) tn z (ball_subset_ball (min_le_right ..) (incl hz))
    have lr:r≤r₂:=min_le_right ..
    refine ⟨an,b.trans (le_trans ?_ d1),c.trans (le_trans ?_ d2)⟩
    · dsimp [A₀,EACJensen16.OldGrowth.scale];gcongr
    · dsimp [A₀,EACJensen16.OldGrowth.scale];gcongr
  obtain ⟨h,h0,hg⟩:=graph_from_partial (g:=g) j K kp (fun z hz=>(ds z hz).1) (ds x (mem_ball_self (inv_pos.mpr pos))).2.1 minor (fun z hz=>(ds z hz).2.2)
  have bas(s)(hs:s∈O):restored w t (h s)∈addClosure V ∧ AnalyticAt ℂ (fun u=>restored w t u) (h s) ∧ ∀i,lin (rowRead w i) (w.s (t,h s))=h s i:=
    hbase t (ball_subset_ball (min_le_left ..) ht) tn _ (ball_subset_ball (min_le_left ..) (incl (dom (hg s hs).2.1)))
  obtain ⟨p,pt,act⟩:=physical_old_disc hq sf.1.1 A L t (fun s=>restored w t (h s)) (O:=O) isOpen_ball z0
    (fun s hs=>(bas s hs).2.1.comp (hg s hs).1)
    (fun s hs=>⟨(bas s hs).1,good _ (dom (hg s hs).2.1), (rawSlow_read A L.eqn _ t).symm.trans ((hg s hs).2.2.2.1.trans root)⟩)
  refine ⟨h,p,h0,pt,?_,?_⟩
  · apply genuine_speed w A _ t tn p pt h (x (other j))
    filter_upwards [isOpen_ball.mem_nhds z0] with s hs
    exact ⟨fun i=>(act s hs).1 (.inr (.inl (w.U i))), (bas s hs).2.2 _, (hg s hs).2.2.1⟩
  · intro s hs
    obtain ⟨ah,small,free,eq,dist,gr⟩:=hg s hs
    exact ⟨ah,small,free,eq.trans root,dist,gr.mono (fun y hy zy=>hy (zy.trans root.symm)),act s hs⟩
end EAC.ResultI.Weighted15.Block16
end
