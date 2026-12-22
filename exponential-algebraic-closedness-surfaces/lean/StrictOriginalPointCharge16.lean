module
public import StrictActualMarkedDisc16
public import StrictPhysicalSpeedBound16
@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
open Set Filter Topology Algebra Polynomial Metric Real MeromorphicOn
open scoped Classical NNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth EACJensen16.Raw16
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_point_charge (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(C:Rows b n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(j:Fin 2)
    (B:DifferentialLeaf (OldRing q A))(P G H:LaurentRing (T B.L) b)(N:ℕ)
    (charge:Charged (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) (freePoly w A (other j)) P G H N):
    ∃cut:Polynomial (OldRing q A),cut≠0 ∧∃f:Presentation n k,
      (∀(η:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(t:ℂ),Fits A η x→cut.eval₂ η.toRingHom t=ambientRead A f t x) ∧
      ∃c≥0,∃r>0,∃u>0,∃d>0,∃J:ℕ,∃D₀:ℝ,∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→
      ∀x∈ball (imagCenter v) (r/2),∀K:ℝ,2≤K→K⁻¹≤r/2→
      let E:=exp (c*scale w.a (t,x));let S:=4*K^3;let T:=2*S^2;let D:=scale w.b (t,x)
      let g:=fixedMark w A (rawSlow A L.eqn) t
      D₀≤D→E≤K→E/r≤K→2*E/r^2≤K→K⁻¹≤‖fderiv ℂ g x (axis2 j)‖→g x=0→
      K⁻¹≤‖fixedMark w A (priorGuard A L.guard) t x‖→K⁻¹≤‖fixedMark w A f t x‖→
      exp (-D)≤priorDiscRadius S J→S≤exp D→exp (-D)≤1/(2*S^(J+1))→
      ∃M:GraphDisc w A q t x j T g,
      let z:=fun i=>rowSlot q A (C i)
      valF B z G M.p 0=0→‖valF B z H M.p 0‖≤exp (-d*D)→
      ∃e∈Icc u (u+1),(N:ℤ)≤∑ᶠs, divisor (valF B z P M.p) (closedBall 0 (exp (-e*D))) s:=by
  classical
  let z:=fun i=>rowSlot q A (C i)
  obtain ⟨up,lo,ln,core⟩:=finite_prior_charge B z _ P G H N charge
  obtain ⟨cut,cn,c,cp,ra,rap,make⟩:=actual_marked_disc hq sf w base v vi A L ord up lo ln
  obtain ⟨f,fe⟩:=old_mark_rep A cut
  obtain ⟨coeff,cz,rl,rlp,logs⟩:=physical_logarithms w C (imagCenter v) vi
  obtain ⟨rb,rbp,geom⟩:=original_sheet_box sf w base v vi
  obtain ⟨u,up0,d,dp,ev⟩:=core coeff cz.le
  obtain ⟨D₀,ev⟩:=eventually_atTop.1 ev
  let r:=min ra (min rl rb)
  have rp:0<r:=lt_min rap (lt_min rlp rbp)
  have oa:r≤ra:=min_le_left ..;have ol:r≤rl:=(min_le_right ..).trans (min_le_left ..);have ob:r≤rb:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨cut,cn,f,fe,c,cp,r,rp,u,up0,d,dp,lo.card,D₀,?_⟩
  intro t ht tn norm x hx K big kr E S T D g dstart val bd1 bd2 minor root good clean radcap expo tiny
  have kp:0<K:=by linarith
  have hxr:x∈ball (imagCenter v) r:=ball_subset_ball (by linarith) hx
  have co:=geom t (ball_subset_ball ob ht) tn x (ball_subset_ball ob hxr)
  have lc:L.live (EAC.graph (restored w t x)):=by
    intro e;have bad:fixedMark w A (priorGuard A L.guard) t x=0:=(priorGuard_read A L.guard t _).trans e
    exact (not_le_of_gt (inv_pos.mpr kp)) (by simpa only [bad,_root_.norm_zero] using good)
  have hit:L.vanishes (EAC.graph (restored w t x)) := (rawSlow_read A L.eqn _ t).symm.trans root
  obtain ⟨η,fit⟩:=printed_old_place hq sf.1.1 A L _ (expo_torus _) co.1 lc hit
  have m₁:E/ra≤K:=le_trans (by dsimp [E];gcongr) bd1
  have m₂:2*E/ra^2≤K:=le_trans (by dsimp [E];gcongr) bd2
  obtain ⟨M,rpos,sub,marks⟩:=make t (ball_subset_ball oa ht) tn x (ball_subset_ball (by linarith) hx)
    j K big (by linarith) val m₁ m₂ minor root good η fit (by rw [fe _ _ _ fit];exact clean)
  refine ⟨M,?_⟩
  intro z' gz hnear
  let r₀:ℝ≥0:=⟨priorDiscRadius S lo.card,rpos.le⟩
  apply ev D dstart M.p r₀ radcap M.speed _ gz hnear
  intro s hs
  have ns:‖s‖≤2*(r₀:ℝ):=by simpa using hs
  have small:s∈ball (0:ℂ) (1/(16*T^3)):=by apply mem_ball.mpr;rw [dist_zero_right];exact ns.trans_lt sub
  have gr:=M.onDisc s small
  obtain ⟨high,low⟩:=marks s hs
  have sK:K≤S:=by dsimp [S];nlinarith [show K≤K^3 by simpa only [pow_one] using pow_le_pow_right₀ (by linarith:1≤K) (show 1≤3 by decide),pow_pos kp 3]
  have tS:S≤T:=by dsimp [T];nlinarith [mul_le_mul_of_nonneg_left (show 1≤S by linarith) (show 0≤S by linarith)]
  have ik:T⁻¹≤K⁻¹:=(inv_le_inv₀ (kp.trans_le (sK.trans tS)) kp).mpr (sK.trans tS)
  have near:M.h s∈ball (imagCenter v) r:=by
    apply mem_ball.mpr;linarith [dist_triangle (M.h s) x (imagCenter v),mem_ball.mp gr.2.1,mem_ball.mp hx]
  refine ⟨⟨fun a h=>(high a h).trans expo,fun a h=>tiny.trans (low a h)⟩,?_,gr.2.2.2.2.2.2.2⟩
  intro i;have e:=gr.2.2.2.2.2.2.1 (.inr (.inl (C i)))
  change M.p.η s (z i)=lin (C i) (restored w t (M.h s)) at e
  rw [e];exact logs t (ball_subset_ball ol ht) tn norm _ (ball_subset_ball ol near) i
end EAC.ResultI.Weighted15.Block16
end
