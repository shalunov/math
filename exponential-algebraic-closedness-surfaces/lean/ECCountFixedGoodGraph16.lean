module
public import ECCountMarkedRadiusCost16
public import ECCountTrueGraphDeficit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem fixed_good_graph (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(C:Rows b n)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(low:AtLeast V (EAC.joint A) (k+1))(high:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃j:Fin 2,∃r>0,∃H>0,∀up lo:Finset (Polynomial (OldRing q A)),0∉lo→∃m:PriorMark q A,∀γ:ℝ,∃c≥0,
      ∀ᶠY:ℝ in atTop,∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→Y=‖t‖⁻¹→∀x∈ball (imagCenter v) r,
      let Z:=Y^w.a;let D:=Y^w.b;let g:=fixedMark w A (rawSlow A L.eqn) t
      exp (-(γ*Z))≤‖fixedMark w A m.form t x‖→g x=0→
      ∃T>0,∃M:GraphDisc w A q t x j T g,∃ρ:ℝ,T≤exp (c*Z) ∧exp (-(c*Z))≤ρ ∧2*ρ<1/(16*T^3) ∧
       ∀s∈closedBall (0:ℂ) (2*ρ),markGood up lo M.p s (c*Z) ∧∀i,‖M.p.η s (rowSlot q A (C i))‖≤H*D:=by
  classical
  obtain ⟨j,mc,mn,mf,mrd,cm,cmp,rm,rmp,mnlow⟩:=actual_minor_cut hq sf st w base A ai sat kp kn low high L pf ker ord v vi
  obtain ⟨ra,rap,disc⟩:=uniform_marked_disc hq sf w base v vi A L ord
  obtain ⟨H,hp,rl,rlp,logs⟩:=physical_logarithms w C (imagCenter v) vi
  obtain ⟨rb,rbp,box⟩:=original_sheet_box sf w base v vi
  obtain ⟨rf,rfp,fact⟩:=PriorMark.uniform_factors (q:=q) (I:=Fin 3) w _ vi ord
  let r:=min ra (min rl (min rb (min rf rm)))
  have rp:0<r:=lt_min rap (lt_min rlp (lt_min rbp (lt_min rfp rmp)))
  have oa:r≤ra:=min_le_left ..;have ol:r≤rl:=(min_le_right ..).trans (min_le_left ..)
  have ob:r≤rb:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have ofac:r≤rf:=(min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have om:r≤rm:=(min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have half:r/2≤r:=by linarith
  refine ⟨j,r/2,by positivity,H,hp,?_⟩;intro up lo clean
  obtain ⟨cut,cn,B₀,bp,make⟩:=disc up lo clean
  obtain ⟨f,fe⟩:=old_mark_rep A cut
  let m₀:PriorMark q A:=⟨mc,mn,mf,mrd⟩
  let m₁:PriorMark q A:=⟨cut,cn,f,fun η x t h=>fe η x t h⟩
  let m₂:PriorMark q A:=⟨guardPoly A L.guard,guardPoly_nonzero hq sf.1.1 A L.guard L.guard_ne,priorGuard A L.guard,fun φ x t ft=>guardPoly_read A L.guard t x φ ft⟩
  let ms:Fin 3→PriorMark q A:=![m₀,m₁,m₂]
  obtain ⟨cl,clp,factors⟩:=fact ms
  refine ⟨PriorMark.product ms,?_⟩;intro γ
  obtain ⟨β,βp,budget⟩:=clock_budget w.pos w.gap bp rp (u:=1) zero_lt_one lo.card (γ+cl+2*cm) 0 1 zero_lt_one
  have βnon:0≤β:=(le_max_right ..).trans βp.le
  obtain ⟨c,cp,price⟩:=prior_cost β βnon lo.card
  refine ⟨c,cp,?_⟩
  filter_upwards [budget,eventually_ge_atTop (1:ℝ)] with Y work y1
  intro t ht nt ts time x hx Z D g mark root
  have expZ:Y^w.a=scale w.a (t,x):=by simp only [time,scale,inv_pow]
  have expD:Y^w.b=scale w.b (t,x):=by simp only [time,scale,inv_pow]
  let K':=exp (β*Z);let S:=4*K'^3;let T:=2*S^2
  obtain ⟨two,kr,_,ek,erd,erk,_,_,_,_⟩:=work
  have kpos:0<K':=exp_pos _
  have za:1≤Z:=one_le_pow₀ y1
  have βm:γ+cl+2*cm≤β:=(le_max_left ..).trans βp.le
  have β₀:γ+cl≤β:=by linarith
  have ht':t∈ball (0:ℂ) r:=ball_subset_ball half ht
  have hx':x∈ball (imagCenter v) r:=ball_subset_ball half hx
  have indiv(i:Fin 3):exp (-((γ+cl)*Z))≤‖fixedMark w A (ms i).form t x‖:=by
    apply depth_lower;exact mark.trans (by simpa only [←expZ] using factors t (ball_subset_ball ofac ht') nt x (ball_subset_ball ofac hx') i)
  have ld(i:Fin 3):K'⁻¹≤‖fixedMark w A (ms i).form t x‖:=depth_to_budget β₀ (zero_le_one.trans za) (indiv i)
  have used:fixedMark w A (priorGuard A L.guard) t x≠0:=_root_.norm_pos_iff.mp ((inv_pos.mpr kpos).trans_le (ld 2))
  have jac:=mnlow t (ball_subset_ball om ht') nt ts x (ball_subset_ball om hx') root used
  have m0:exp (-((γ+cl)*Z))≤‖fixedMark w A mf t x‖:=indiv 0
  change Z=scale w.a (t,x) at expZ
  rw [←expZ] at jac
  have minor:K'⁻¹≤‖fderiv ℂ g x (axis2 j)‖:=depth_to_budget βm (zero_le_one.trans za) (minor_lower (m0.trans jac))
  have live:L.live (EAC.graph (restored w t x)):=fun e=>used ((priorGuard_read A L.guard t _).trans e)
  obtain ⟨η,ft⟩:=printed_old_place hq sf.1.1 A L _ (expo_torus _) (box t (ball_subset_ball ob ht') nt x (ball_subset_ball ob hx')).1 live ((rawSlow_read A L.eqn _ t).symm.trans root)
  change K'⁻¹≤r/2 at kr
  have z1:exp (B₀*scale w.a (t,x))/ra≤K':=by rw [←expZ];exact (div_le_div_of_nonneg_left (exp_pos _).le rp oa).trans erd
  have z2:2*exp (B₀*scale w.a (t,x))/ra^2≤K':=by rw [←expZ];exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos rp) (by gcongr)).trans erk
  obtain ⟨M,pr,sub,marks⟩:=make t (ball_subset_ball oa ht') nt x (ball_subset_ball (by linarith) hx) j K' two (by linarith) (by simpa only [←expZ] using ek)
    z1 z2
    minor root (ld 2) η ft (by rw [fe η _ t ft];exact ld 1)
  obtain ⟨su,tu,rlo,llo⟩:=price Z za
  refine ⟨T,by dsimp [T,S];positivity,M,priorDiscRadius S lo.card,tu,rlo,sub,?_⟩
  intro s hs
  obtain ⟨upper,lower⟩:=marks s hs
  have sb:s∈ball (0:ℂ) (1/(16*T^3)):=closedBall_subset_ball sub hs
  have gr:=M.onDisc s sb
  have sk:K'≤S:=by dsimp [S];nlinarith [show K'≤K'^3 by simpa only [pow_one] using pow_le_pow_right₀ (by linarith:1≤K') (show 1≤3 by decide),pow_pos kpos 3]
  have st:S≤T:=by dsimp [T];nlinarith [mul_le_mul_of_nonneg_left (show 1≤S by linarith) (show 0≤S by linarith)]
  have ik:T⁻¹≤K'⁻¹:=(inv_le_inv₀ (kpos.trans_le (sk.trans st)) kpos).mpr (sk.trans st)
  have near:M.h s∈ball (imagCenter v) r:=by apply mem_ball.mpr;linarith [dist_triangle (M.h s) x (imagCenter v),mem_ball.mp gr.2.1,mem_ball.mp hx]
  refine ⟨⟨fun a ha=>(upper a ha).trans su,fun a ha=>llo.trans (lower a ha)⟩,?_⟩
  intro i
  have eq:=gr.2.2.2.2.2.2.1 (.inr (.inl (C i)))
  change M.p.η s (rowSlot q A (C i))=lin (C i) (restored w t (M.h s)) at eq
  change D=scale w.b (t,x) at expD
  rw [eq,expD];exact logs t (ball_subset_ball ol ht') nt ts _ (ball_subset_ball ol near) i
end EAC.ResultI.Weighted15.Block16
end
