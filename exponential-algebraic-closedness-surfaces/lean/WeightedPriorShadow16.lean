module
public import WeightedPencilMassCeiling16
@[expose] public section
noncomputable section
set_option maxHeartbeats 680000
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open DepthCut
theorem remove_prior {ι:Type*}{l:Filter ι}(e:Frame){U T:Set Plane}(op:IsOpen U)(ct:IsCompact T)(B:PencilBank e U)
    {χ ψ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)(ss:ContDiff ℝ 2 ψ)(hs:HasCompactSupport ψ)
    (sn:∀p,0≤ψ p)(one:∀p∈tsupport χ,ψ p=1)(su:tsupport χ⊆U)(st:tsupport χ⊆T)(pu:tsupport ψ⊆U)(pt:tsupport ψ⊆T)
    (F:ι→Plane→ℂ)(D A:ι→ℝ)(H:ι→Plane→ℝ)(prior:ι→Plane→ℂ)(g:Plane→ℂ)
    (ag:∀p,AnalyticAt ℂ g p)(nz:∀ᵐp:Plane ∂volume,g p≠0)
    (floor:∀K⊆U,IsCompact K→(∀p∈K,g p≠0)→∃m:ℕ,∀ᶠt in l,∀p∈K,Real.exp (-(m:ℝ)*A t)<‖prior t p‖)
    {b:ℝ}(bp:0≤b)(late:∀ᶠt in l,0<D t∧AnalyticOnNhd ℂ (F t) U∧∀p∈U∩T,|H t p|≤b)
    (read:∀f:Plane→ℝ,ContDiff ℝ 2 f→HasCompactSupport f→(∀p,0≤f p)→tsupport f⊆tsupport χ→
      ∀u>0,∀ᶠt in l,(∫⁻z,ENNReal.ofReal |error e B (F t) f (H t) (D t) z|)≤ENNReal.ofReal u):
    ∀ε>0,∃m:ℕ,∀ᶠt in l,
      ENNReal.ofReal (2*Real.pi/D t)*(∫⁻z,fullTestedMass (equation e z) (F t)
        (fun p=>if ‖prior t p‖≤Real.exp (-(m:ℝ)*A t) then ENNReal.ofReal (χ p) else 0))≤ENNReal.ofReal ε:=by
  have cg:=continuous_iff_continuousAt.mpr (fun p=>(ag p).continuousAt)
  obtain ⟨h,hb⟩:=ct.bddAbove_image (f:=fun p=>‖g p‖) cg.norm.continuousOn
  let h':=max 0 h
  have hp:0≤h':=le_max_left ..
  have hi(p)(pm:p∈U∩T):‖g p‖≤Real.exp h':=by
    exact (hb (mem_image_of_mem _ pm.2)).trans ((le_max_right 0 h).trans (Real.add_one_le_exp h'|>.trans' (by linarith)))
  obtain ⟨finite,small⟩:=small_stationary e op ct B g cg nz
  intro ε ep
  let u:=ε/(b+2);have up:0<u:=div_pos ep (by linarith)
  have eb:u*(b+2)=ε:=by dsimp [u];field_simp
  have chosen:=stationary_cut_small e op ct.isClosed.measurableSet B g ag sc hc nn ss hs sn one su st pu pt hp hi finite small u up
  obtain ⟨c,curv,cp⟩:=(chosen.and (self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)))).exists
  have cpos:0<c:=cp
  let K:={p∈tsupport χ|Real.exp (-4/c)≤‖g p‖}
  have kc:IsCompact K:=hc.inter_right (isClosed_le continuous_const cg.norm)
  have kn(p)(pm:p∈K):g p≠0:=norm_pos_iff.mp ((Real.exp_pos _).trans_le pm.2)
  obtain ⟨m,low⟩:=floor K (fun p h=>su h.1) kc kn
  let f:=badCut χ c g
  obtain ⟨fc,fh,fs,fn,fl⟩:=bad_cutoff sc hc nn su (fun p _=>ag p) cpos
  refine ⟨m,?_⟩;filter_upwards [late,low,read f fc fh fn fs u up] with t lt0 lo pay
  let ω:=fun p=>if ‖prior t p‖≤Real.exp (-(m:ℝ)*A t) then ENNReal.ofReal (χ p) else 0
  have wt(p):ω p≤ENNReal.ofReal (f p):=by
    by_cases zz:‖prior t p‖≤Real.exp (-(m:ℝ)*A t)
    · rw [show ω p=ENNReal.ofReal (χ p) from if_pos zz]
      by_cases pm:p∈tsupport χ
      · have near:‖g p‖≤Real.exp (-4/c):=le_of_not_ge (fun far=>(lo p ⟨pm,far⟩).not_ge zz)
        rw [show f p=χ p from fl p near]
      · simp [image_eq_zero_of_notMem_tsupport pm]
    · rw [show ω p=0 from if_neg zz];exact bot_le
  have dom z:fullTestedMass (equation e z) (F t) ω≤fullTestedMass (equation e z) (F t) (fun p=>ENNReal.ofReal (f p)):=by
    unfold fullTestedMass;exact ENNReal.tsum_le_tsum fun p=>mul_le_mul_left (wt p) _
  calc _≤ENNReal.ofReal (2*Real.pi/D t)*(∫⁻z,fullTestedMass (equation e z) (F t) (fun p=>ENNReal.ofReal (f p))):=mul_le_mul_right (lintegral_mono dom) _
       _≤_:=mass_ceiling e op B lt0.2.1 fc fh fn (fs.trans su) (fs.trans st) (H t) bp lt0.2.2 lt0.1
       _≤ENNReal.ofReal u+ENNReal.ofReal b*ENNReal.ofReal u:=add_le_add pay (mul_le_mul_right curv _)
       _≤_:=by rw [←ENNReal.ofReal_mul bp,←ENNReal.ofReal_add up.le (mul_nonneg bp up.le)];apply ENNReal.ofReal_le_ofReal;nlinarith
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
