module
public import WeightedPencilCut16
@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open DepthCut
theorem stationary_cut_small (e:Frame){U T:Set Plane}(op:IsOpen U)(tm:MeasurableSet T)
    (B:PencilBank e U)(g:Plane→ℂ)(ag:∀p,AnalyticAt ℂ g p)
    {χ ψ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)
    (ss:ContDiff ℝ 2 ψ)(hs:HasCompactSupport ψ)(sn:∀p,0≤ψ p)(one:∀p∈tsupport χ,ψ p=1)
    (su:tsupport χ⊆U)(st:tsupport χ⊆T)(pu:tsupport ψ⊆U)(pt:tsupport ψ⊆T)
    {h:ℝ}(hp:0≤h)(hi:∀p∈U∩T,‖g p‖≤Real.exp h)(finite:totArea e B T≠⊤)
    (small:∀u>0,∃m:ℝ,0≤m∧totArea e B (T∩depthRegion U g (Real.exp (-m)))≤ENNReal.ofReal u):
    ∀ε>0,∀ᶠc:ℝ in 𝓝[>]0,
      (∫⁻z,∫⁻x,ENNReal.ofReal |curveLevi (badCut χ c g) ((B z).point x) ((B z).vel x)| ∂(B z).paramVolume)≤ENNReal.ofReal ε:=by
  obtain ⟨k,kn,est⟩:=pencil_cut_price sc hc nn
  let b:=(totArea e B T).toReal
  have bp:0≤b:=ENNReal.toReal_nonneg
  intro ε ep
  let η:=ε/(4*(b+1))
  have ηp:0<η:=by dsimp [η];positivity
  have ηb:η*(b+1)=ε/4:=by dsimp [η];field_simp <;>ring
  let K:=2*k^2/η
  have Kp:0≤K:=by dsimp [K];positivity
  let u:=ε/(4*(k+2*K+3))
  have up:0<u:=by dsimp [u];positivity
  have uf:u*(k+2*K+3)=ε/4:=by dsimp [u];field_simp <;>ring
  obtain ⟨m,mp,prev⟩:=small u up
  have cur:=pencil_gate_small sc hc nn e op tm su st B g (fun p _=>ag p) hp hi finite small u up
  have aux:=pencil_gate_small ss hs sn e op tm pu pt B g (fun p _=>ag p) hp hi finite small u up
  filter_upwards [cur,aux,self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity:0<(1:ℝ)/(m+1)))] with c ca cb cp cm
  have cpos:0<c:=cp
  have ca':c*(m+1)<1:=(lt_div_iff₀ (by positivity)).mp (show c<1/(m+1) from cm)
  have ord:(-2:ℝ)/c≤ -m:=by apply (div_le_iff₀ cpos).mpr;nlinarith
  have sub:T∩depthRegion U g (Real.exp (-2/c))⊆T∩depthRegion U g (Real.exp (-m)):=fun p h=>⟨h.1,h.2.1,h.2.2.trans (Real.exp_le_exp.mpr ord)⟩
  have le:(totArea e B (T∩depthRegion U g (Real.exp (-2/c))))≤ENNReal.ofReal u:=(lintegral_mono fun z=>measure_mono (μ:=(B z).area) sub).trans prev
  let C:=fun f d sq=>∫⁻z,curvature (B z) f (DepthCut.potential g c d sq)
  have f:C χ 4 false+C χ 3 false≤ENNReal.ofReal u+ENNReal.ofReal u:=add_le_add (ca 4 (by constructor <;> norm_num) false) (ca 3 (by constructor <;> norm_num) false)
  have g':C ψ 4 true+C ψ 3 true≤ENNReal.ofReal u+ENNReal.ofReal u:=add_le_add (cb 4 (by constructor <;> norm_num) true) (cb 3 (by constructor <;> norm_num) true)
  refine (est e op tm su st B g ag ψ ss hs pu sn one c cpos η ηp).trans ((add_le_add (add_le_add (add_le_add (mul_le_mul_right le _) le_rfl) f) (mul_le_mul_right g' _)).trans ?_)
  change ENNReal.ofReal k*_+ENNReal.ofReal η*totArea e B T+(_+_)+ENNReal.ofReal K*(_+_)≤_
  rw [←show ENNReal.ofReal b=totArea e B T from ENNReal.ofReal_toReal finite]
  simp (disch:=positivity) only [←ENNReal.ofReal_mul,←ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal;nlinarith
theorem small_stationary (e:Frame){U T:Set Plane}(op:IsOpen U)(ct:IsCompact T)(B:PencilBank e U)(g:Plane→ℂ)
    (cg:Continuous g)(nz:∀ᵐp:Plane ∂volume,g p≠0):
    totArea e B T≠⊤∧∀u>0,∃m:ℝ,0≤m∧totArea e B (T∩depthRegion U g (Real.exp (-m)))≤ENNReal.ofReal u:=by
  let E:ℕ→Set Plane:=fun m=>U∩(T∩depthRegion U g (Real.exp (-(m:ℝ))))
  have tm:=ct.isClosed.measurableSet
  have em j:MeasurableSet (E j):=op.measurableSet.inter (tm.inter (depthRegion_meas op cg.continuousOn _))
  have anti:Antitone E:=by intro m n le p h;exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (Real.exp_le_exp.mpr (by exact_mod_cast neg_le_neg (show (m:ℤ)≤n by exact_mod_cast le)))⟩
  have bound j:volume (E j)≠⊤:=ne_top_of_le_ne_top ct.measure_lt_top.ne (measure_mono fun p b=>b.2.1)
  have zero:volume (⋂j,E j)=0:=by
    rw [measure_eq_zero_iff_ae_notMem];filter_upwards [nz] with p hp h
    have z:=Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    obtain ⟨j,hj⟩:=(z.eventually_lt_const (norm_pos_iff.mpr hp)).exists
    exact hj.not_ge ((mem_iInter.mp h j).2.2.2)
  have conv:=tendsto_measure_iInter_atTop (fun j=>(em j).nullMeasurableSet) anti ⟨0,bound 0⟩
  rw [zero] at conv
  let j:=ENNReal.ofReal (‖e (0,1)‖^2)*ENNReal.ofReal (frameJac e)
  have jf:j≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have mult:=ENNReal.Tendsto.const_mul (a:=j) conv (Or.inr jf)
  rw [mul_zero] at mult
  refine ⟨?_,?_⟩
  · rw [totArea,(integrated_area e op tm B).2]
    exact ENNReal.mul_ne_top jf (ne_top_of_le_ne_top ct.measure_lt_top.ne (measure_mono inter_subset_right))
  · intro u hu
    obtain ⟨m,sm⟩:=(mult.eventually_lt_const (ENNReal.ofReal_pos.mpr hu)).exists
    refine ⟨m,Nat.cast_nonneg m,?_⟩;rw [totArea,(integrated_area e op (tm.inter (depthRegion_meas op cg.continuousOn _)) B).2]
    exact sm.le
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
