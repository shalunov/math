module
public import ECCountPitchBoundary16
public import ECCountUniformCurveArea16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Uniform Phase15 EACJensen16 EACJensen16.Raw16 StrictCone StrictCone.Freeze15 BoundaryNet Wronskian16
variable {n:ℕ}{V:Set (Point n)}
theorem fixed_curve_area (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃O∈𝓝 (Freeze15.center v),IsOpen O ∧
    ∀{p b k:ℕ}(H:Rows b n)(L:ℕ),(∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)→
    ∀c:Fin b→Fin p,∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀(a:Fin b→Fin p)(F:Fin k→MvPolynomial (Vars p 3 n b) ℂ)(G:MvPolynomial (Vars p 3 n b) ℂ)
      (ψ:Vec 3→ℂ→ℂ),Readable ψ→∃B:ℕ,LocalAreaBudget w ε U O H L c a F G ψ B:=by
  classical
  obtain ⟨A,ac,eqA⟩:=code
  obtain ⟨O,hO,oo,os⟩:=_root_.mem_nhds_iff.mp eqA
  refine ⟨O,oo.mem_nhds os,oo,?_⟩
  intro p b k H L ord c
  obtain ⟨ε,ep,U,un,uo,bd⟩:=guarded_pitch w _ inside H L ord c
  refine ⟨ε,ep,U,un,uo,?_⟩
  intro a F G ψ rd
  obtain ⟨B,bnd⟩:=readout_area (observed_coded (raw_coded A ac 1 H (Fin.succ∘c) (Fin.succ∘a) (cutBundle F G)) rd)
  refine ⟨B,?_⟩
  intro t tn ts y yu q cq I ctr χ Ω parts C guards obs sm T mt hit
  apply bnd _ χ Ω parts C obs (fun z=>encode (Fin.cons z q)) _ sm T mt hit
  intro i z hz
  obtain ⟨zo,eq,zu,zy⟩:=guards i z hz
  have qs:Fin.cons t (Fin.tail (χ i z))=χ i z:=eq ▸ Fin.cons_self_tail _
  have cp:=qs ▸ (bd t _ y zu yu tn ts zy q cq)
  have nz:(χ i z) 0≠0:=eq ▸ tn
  filter_upwards [oo.mem_nhds zo, ((continuous_apply (0:Fin 3)).continuousAt (x:=χ i z)).eventually_ne nz,cp] with x xo xn xc z'
  apply observed_value
  intro v'
  have hcap:∀j,-Real.pi<(Raw16.shift H (Fin.succ∘c) (Fin.cons v' q) (jointPhysical w x) j/(1:ℕ)).im ∧
    (Raw16.shift H (Fin.succ∘c) (Fin.cons v' q) (jointPhysical w x) j/(1:ℕ)).im≤Real.pi:=by simpa only [Raw16.cap,Raw16.shift,Function.comp_apply,Fin.cons_succ] using xc
  exact (on_box (jointPhysical w) x (hO xo xn) (by decide:0<1) H (Fin.succ∘c) (Fin.succ∘a) (cutBundle F G) (Fin.cons v' q) hcap).trans (perturbed ..)
theorem fixed_pitch_boundary (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∀{p b:ℕ}(H:Rows b n)(L:ℕ),
    (∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)→∀c:Fin b→Fin p,
    ∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧∀(a:Fin b→Fin p)(F G:MvPolynomial (Vars p 3 n b) ℂ),∃K B:ℕ,
    ∀(t:ℂ),t≠0→‖t‖≤1→∀y:Vec 2,(t,y)∈U→∀q:Vec p,(∀j,q (c j)=addMap H (restored w t y) j)→
    ∀(mid:CR 2)(r δ level:ℝ),0<r→0<δ→0≤level→
    (∀x∈cubePart mid r,vecClock (t,x)∈O ∧ (t,pairVec x)∈U ∧dist (pairVec x) y≤ε*‖t‖^L)→
    let f:=fiberValue (jointPhysical w) H c a q t F;let g:=fiberValue (jointPhysical w) H c a q t G
    ∃N:ℕ,(N:ℝ)≤2+B*r/δ ∧ ∃centers:Fin K→Fin N→CR 2,∀x∈cubePart mid r,
      x∈depthBoundary f g level→¬f=ᶠ[𝓝 x] 0→∃i j,∀v,|planeHome x v-centers i j v|≤δ:=by
  obtain ⟨A,ac,hit⟩:=code
  obtain ⟨O,sub,oo,ctr⟩:=_root_.mem_nhds_iff.mp hit
  refine ⟨O,oo.mem_nhds ctr,oo,?_⟩;intro p b H L ord c
  obtain ⟨ε,ep,U,un,op,cap'⟩:=guarded_pitch w _ inside H L ord c
  obtain ⟨W,win,wo,wb⟩:=_root_.mem_nhds_iff.mp ((w.hol (imagCenter v) inside).eventually_analyticAt)
  refine ⟨ε,ep,U∩W,inter_mem un (wo.mem_nhds wb),op.inter wo,?_⟩
  intro a F G
  let c':=Fin.succ∘(Fin.succ∘c);let a':=Fin.succ∘(Fin.succ∘a)
  let P:=cutBundle (fixOld F) (MvPolynomial.rename upVar G)
  let R:=Raw16.raw A 1 H c' a' P
  obtain ⟨K,B,net⟩:=guarded_boundary_net (raw_coded A ac 1 H c' a' P)
  refine ⟨K,B,?_⟩;intro t tn ts y yu q cq mid r δ level rp lp ap inP f g
  have raw(x:Plane)(hx:x∈cubePart mid r):GermRead (R:=R) (F:=f) (G:=g) q t x:=by
    obtain ⟨xo,xu,xy⟩:=inP x hx
    have cp:∀ᶠz in 𝓝 (vecClock (t,x)),cap 1 H c q (jointPhysical w) z:=by
      rw [clock_cons];exact cap' t _ y xu.1 yu.1 tn ts xy q cq
    have nn:∀ᶠz in 𝓝 (vecClock (t,x)),z 0≠0:=(continuous_apply (0:Fin 3)).continuousAt.eventually_ne (show vecClock (t,x) 0≠0 from tn)
    have adm:ContinuousAt (fun v:Plane=>vecClock (t,v)) x:=vecClock.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have near:∀ᶠz in 𝓝 (vecClock (t,x)),z∈O ∧cap 1 H c q (jointPhysical w) z ∧ z 0≠0:=inter_mem (oo.mem_nhds xo) (cp.and nn)
    filter_upwards [adm.eventually near] with z hz e
    have cap'':∀i,-Real.pi<(Raw16.shift H c' (Fin.cons e (Fin.cons t q)) (jointPhysical w (vecClock (t,z))) i/1).im ∧ (Raw16.shift H c' (Fin.cons e (Fin.cons t q)) (jointPhysical w (vecClock (t,z))) i/1).im≤Real.pi:=by simpa [c',cap,Raw16.shift] using hz.2.1
    have zz:=(on_box (jointPhysical w) (vecClock (t,z)) (sub hz.1 hz.2.2) (by decide:0<1) H c' a' P _ (by simpa only [Nat.cast_one] using cap'')).trans (read_fixed _ H c a q t e (t,z) F G)
    exact zz.trans (and_iff_right rfl)
  have hol(x:Plane)(hx:x∈cubePart mid r):AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x:=by
    have atx:AnalyticAt ℂ (jointPhysical w) (vecClock (t,x)):=by
      apply joint_hol _ _ tn;rw [clock_cons];simpa only [unpack,Fin.cons_zero,Fin.cons_succ] using (show AnalyticAt ℂ w.s (t,pairVec x) from win (inP x hx).2.1.2)
    exact ⟨fiberValue_analytic _ _ _ _ _ _ F _ atx,fiberValue_analytic _ _ _ _ _ _ G _ atx⟩
  let N:=⌈(B:ℝ)*r/δ⌉₊+1
  have np:0<N:=Nat.succ_pos _
  have qp:0≤(B:ℝ)*r/δ:=by positivity
  have hh:(N:ℝ)≤2+B*r/δ:=by dsimp [N];push_cast;linarith [Nat.ceil_lt_add_one qp]
  obtain ⟨C,bc⟩:=net q t f g mid r level rp ap raw hol N np
  have nf:0<(N:ℝ):=by exact_mod_cast np
  have le:(B:ℝ)*r/δ≤N:=by dsimp [N];push_cast;linarith [Nat.le_ceil ((B:ℝ)*r/δ)]
  have upper:r*((N:ℝ)⁻¹*B)≤δ:=by
    have h:=(div_le_iff₀ lp).mp le
    calc r*((N:ℝ)⁻¹*B)=((B:ℝ)*r)/N:=by ring
         _≤δ:=(div_le_iff₀ nf).mpr (by linarith)
  refine ⟨N,hh,C,?_⟩;intro x hx hz non
  obtain ⟨i,j,vals⟩:=bc x hx hz non
  exact ⟨i,j,fun v=>(vals v).trans upper⟩
end EAC.ResultI.Weighted15.Divisor16
end
