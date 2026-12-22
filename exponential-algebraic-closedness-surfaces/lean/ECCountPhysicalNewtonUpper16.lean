module
public import ECCountPhysicalEnvelope16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def upperOnNewton (w:WeightedContact V)(v:Fin 2→ℝ)(C:Rows b n)(S:Finset (Row b))(hs:S.Nonempty)(g:ℂ→Vec 2→ℂ)(r:ℝ):Prop:=
  ∀ε>0,∀ᶠY:ℝ in atTop,∀z∈ball (planeCenter v) r,‖vectorRead g Y z‖≤exp (Y^w.b*(sourceHeight w C S hs Y z+ε))
theorem newton_upper (w:WeightedContact V)(v:Fin 2→ℝ)(C:Rows b n)(S:Finset (Row b))(hs:S.Nonempty)(g:ℂ→Vec 2→ℂ)
    {r c:ℝ}(rp:0<r)
    (up:∀t∈ball (0:ℂ) r,t≠0→∀z∈ball (imagCenter v) r,∀H:ℝ,(∀i∈S,(lin i (addMap C (restored w t z))).re≤H)→
      ‖g t z‖≤S.card*exp (c*scale w.a (t,z)+H)):upperOnNewton w v C S hs g r:=by
  obtain ⟨_,sep,_,dt⟩:=previous_pitch_separation (X:=fun Y:ℝ=>Y) tendsto_id w.pos w.gap
  let q:ℝ:=S.card
  have qp:0<q:=by dsimp [q];exact_mod_cast Finset.card_pos.mpr hs
  have cost:Tendsto (fun Y:ℝ=>log q/(Y^w.b)+c*(Y^w.a/Y^w.b)) atTop (𝓝 0):=by
    simpa only [Pi.inv_apply,div_eq_mul_inv,zero_add,mul_zero,add_zero] using ((tendsto_const_nhds (x:=log q)).mul dt.inv_tendsto_atTop).add ((tendsto_const_nhds (x:=c)).mul sep)
  intro ε ep
  have time:∀ᶠY in atTop,chartClock Y∈ball 0 r:=(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds _ rp)
  filter_upwards [cost.eventually (eventually_lt_nhds ep),time,eventually_gt_atTop (0:ℝ)] with Y cheap ht yp
  intro z hz
  have nt:chartClock Y≠0:=by apply norm_pos_iff.mp;rw [chartClock_spec yp];positivity
  let a:=addMap C (restored w (chartClock Y) (pairVec z))
  let H:=newtonMax S hs a
  have ins:pairVec z∈ball (imagCenter v) r:=(pairVec_center v ▸ pairVec_dist z (planeCenter v)).trans_lt hz
  have ub:=up _ ht nt _ ins H (fun i hi=>Finset.le_sup' (f:=fun i=>(lin i a).re) hi)
  change ‖g _ (pairVec z)‖≤exp (Y^w.b*(H/Y^w.b+ε))
  apply ub.trans
  rw [show scale w.a (chartClock Y,pairVec z)=Y^w.a by simp [scale,chartClock_spec yp]]
  change q*exp _≤_
  rw [←exp_log qp,←exp_add];apply exp_le_exp.mpr
  have powp:0<Y^w.b:=pow_pos yp _
  rw [show log q/Y^w.b+c*(Y^w.a/Y^w.b)=(log q+c*Y^w.a)/Y^w.b by ring] at cheap
  have l:=(div_lt_iff₀ powp).mp cheap
  rw [mul_add,show Y^w.b*(H/Y^w.b)=H by field_simp];nlinarith
theorem source_upper_on_newton (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(C:Rows b n)
    (ord:RowBudget w A w.a):
    ∃r>0,(∀Q:LaurentOver (baseRing q A) b,∀hs:Q.coeff.support.Nonempty,
      upperOnNewton w v C Q.coeff.support hs (fun t z=>physicalCut A C Q (graph (restored w t z))) r) ∧
    (∀(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T B.L) b)(D:ResidualPresentation A B P)(hs:P.coeff.support.Nonempty),
      upperOnNewton w v C P.coeff.support hs (fun t z=>D.atPoint C t (restored w t z)) r):=by
  obtain ⟨r,rp,fst⟩:=printed_max_upper (q:=q) (b:=b) w _ vi A ord
  obtain ⟨s,sp,snd⟩:=original_max_upper (q:=q) (b:=b) w _ vi A ord
  refine ⟨min r s,lt_min rp sp,?_,?_⟩
  · intro Q hs;obtain ⟨c,cp,hi⟩:=fst Q C
    exact newton_upper w v C _ hs _ (lt_min rp sp) (fun t ht nt x hx=>hi t (ball_subset_ball (min_le_left ..) ht) nt x (ball_subset_ball (min_le_left ..) hx))
  · intro B P D hs;obtain ⟨c,cp,hi⟩:=snd B P C D
    exact newton_upper w v C _ hs _ (lt_min rp sp) (fun t ht nt x hx=>hi t (ball_subset_ball (min_le_right ..) ht) nt x (ball_subset_ball (min_le_right ..) hx))
end EAC.ResultI.Weighted15.Divisor16
end
