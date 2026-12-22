module
public import ECCountPhysicalDeficitRead16
public import StrictResidualDenMembership16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem graph_deficit_root (w:WeightedContact V)(A:Rows k n)(C:Rows b n)(B:DifferentialLeaf (OldRing q A))
    (P:LaurentRing (Clock.T B.L) b)(L:ResidualPresentation A B P)(j:Fin 2)
    (jet:PriorJet (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) P (freePoly w A (Raw16.other j))):
    ∃up lo:Finset (Polynomial (OldRing q A)),0∉lo ∧∀ε>0,∃δ>0,∀c≥0,∀H₀≥0,∀ᶠX:ℝ in atTop,
    let Z:=X^w.a;let D:=X^w.b
    ∀t x T g,∀M:GraphDisc w A q t x j T g,∀r:ℝ,0<T→T≤exp (c*Z)→exp (-(c*Z))≤r→2*r<1/(16*T^3)→
    (∀s∈closedBall (0:ℂ) (2*r),markGood up lo M.p s (c*Z) ∧∀i,‖M.p.η s (rowSlot q A (C i))‖≤H₀*D)→
    ∃α∈P.coeff.support,let H:=(lin α (addMap C (restored w t x))).re
      (∀i∈P.coeff.support,(lin i (addMap C (restored w t x))).re≤H) ∧
      (‖L.atPoint C t (restored w t x)‖≤exp (H-ε*D)→
        ∃s∈ball (0:ℂ) r,let y:=M.h s
          dist y x≤exp (-(δ*D)) ∧ g y=0 ∧ L.atPoint C t (restored w t y)=0 ∧
          analyticOrderAt (fun v=>L.atPoint C t (restored w t (M.h v))) s≠⊤):=by
  classical
  let zz:=fun i=>rowSlot q A (C i)
  obtain ⟨up,lo,clean,run⟩:=marked_deficit_zero w.pos w.gap B zz _ P jet
  let ll:=insert (residueDen B P) (lo∪denominators B P)
  have live:0∉ll:=by simp only [ll,Finset.mem_insert,Finset.mem_union];rintro (e|e|e);exact residueDen_ne B P e.symm;exact clean e;exact den_ok B P e
  refine ⟨up,ll,live,?_⟩;intro ε ep
  obtain ⟨u,up₀,force⟩:=run (ε/2) (by positivity)
  refine ⟨u/2,by positivity,?_⟩;intro c cp H₀ hp
  filter_upwards [force c cp H₀ hp,Raw16.scale_absorb w.gap c (log 2) (u/2) (by positivity),
    Raw16.scale_absorb w.gap c 0 (ε/2) (by positivity),eventually_ge_atTop (1:ℝ)] with X F uc ec xp
  intro Z D t x T g M r tp cost rad sub localData
  have rp:0<r:=(exp_pos _).trans_le rad
  have Dp:0<D:=pow_pos (zero_lt_one.trans_le xp) _
  have remove:∀s∈closedBall (0:ℂ) (2*r),markGood up lo M.p s (c*Z) ∧(∀i,‖M.p.η s (zz i)‖≤H₀*D) ∧∀h:OldRing q A,AnalyticAt ℂ (fun v=>M.p.η v h) s:=by
    intro s hs
    have held:=localData s hs
    exact ⟨⟨held.1.1,fun f hf=>held.1.2 _ (by simp [ll,hf])⟩,held.2,(M.onDisc s (closedBall_subset_ball sub hs)).2.2.2.2.2.2.2⟩
  obtain ⟨α,αp,mx,empty⟩:=F M.p r rad M.speed remove
  have z0:(0:ℂ)∈ball (0:ℂ) (1/(16*T^3)):=mem_ball_self (by positivity)
  have coord(i:Row b):M.p.η 0 (weightArg zz i)=lin i (addMap C (restored w t x)):=by simpa only [M.origin,zz] using adapted_height_read M C i 0 z0
  let H:=(lin α (addMap C (restored w t x))).re
  have okH:(M.p.η 0 (weightArg zz α)).re=H:=congrArg Complex.re (coord α)
  rw [okH] at mx empty
  refine ⟨α,αp,?_⟩;intro _;refine ⟨fun i hi=>by rw [←coord i];exact mx i hi,?_⟩;intro low
  have nz(s:ℂ)(hs:s∈ball 0 (2*r))(a)(ha:a∈P.coeff.support):M.p.poly (displayTime B (P.coeff a)).den s≠0:=by
    apply _root_.norm_ne_zero_iff.mp
    have da:(displayTime B (P.coeff a)).den∈denominators B P:=residual_den_mem B P ha
    have mem:(displayTime B (P.coeff a)).den∈ll:=by simp [ll,da]
    exact ((exp_pos _).trans_le ((localData s (ball_subset_closedBall hs)).1.2 _ mem)).ne'
  have h00:(0:ℂ)∈ball (0:ℂ) (2*r):=mem_ball_self (by positivity)
  have eval0:=L.actual C t _ M.p 0 M.clock (M.onDisc 0 z0).2.2.2.2.2.2.1 (nz 0 h00)
  rw [M.origin] at eval0
  rw [eval0,norm_mul] at low
  have den:exp (-(c*Z))≤‖M.p.poly (residueDen B P) 0‖:=(localData 0 (ball_subset_closedBall h00)).1.2 _ (Finset.mem_insert_self ..)
  have q:‖valF B zz P M.p 0‖≤exp (H-ε/2*D):=by
    apply (mul_le_mul_iff_right₀ (exp_pos (-(c*Z)))).mp
    calc
      _≤‖M.p.poly (residueDen B P) 0‖*‖valF B zz P M.p 0‖:=by gcongr
      _≤exp (H-ε*D):=low
      _≤_:=by rw [←exp_add];apply exp_le_exp.mpr;change c*Z+0≤ε/2*D at ec;linarith
  obtain ⟨s,hs,zero,iso⟩:=empty q
  change c*Z+log 2≤u/2*D at uc
  have logp:0<log 2:=log_pos (by norm_num)
  have ur:exp (-(u*D))<r:=lt_of_lt_of_le (exp_lt_exp.mpr (by nlinarith [mul_pos up₀ Dp])) rad
  have sr:=closedBall_subset_ball ur hs
  have sb:s∈ball (0:ℂ) (2*r):=ball_subset_ball (by linarith) sr
  have tr:=L.deficit_transport M C sub.le nz s sb
  refine ⟨s,sr,?_⟩;intro y
  refine ⟨tr.2.2.2.trans ?_,tr.2.2.1,tr.1.mpr zero,fun dead=>iso (tr.2.1.mp dead)⟩
  have sn:‖s‖≤exp (-(u*D)):=by simpa only [mem_closedBall,dist_zero_right] using hs
  calc
    _≤(2*exp (c*Z))*exp (-(u*D)):=by gcongr
    _=exp (log 2+c*Z+ -(u*D)):=by rw [exp_add,exp_add,exp_log (by norm_num:(0:ℝ)<2)]
    _≤exp (-(u/2*D)):=by apply exp_le_exp.mpr;linarith
end EAC.ResultI.Weighted15.Block16
end
