module
public import StrictPrintedFreeDisc16
public import StrictPrintedGuardCollar16
public import StrictPriorClockRadii16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth EACJensen16.Raw16
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
structure GraphDisc (w:WeightedContact V)(A:Rows k n)(q:(Point n→ℂ)→ₐ[ℂ]K)(t:ℂ)(x:Vec 2)(j:Fin 2)(T:ℝ)(g:Vec 2→ℂ) where
  h:ℂ→Vec 2
  p:OldArc (addRead q A) (mulRead q A)
  origin:h 0=x
  clock:p.clock=t
  speed:Mero.D (p.readM (freePoly w A (other j)))=1
  onDisc:∀s∈ball (0:ℂ) (1/(16*T^3)),
        AnalyticAt ℂ h s ∧h s∈ball x T⁻¹ ∧h s (other j)=s+x (other j) ∧ g (h s)=0 ∧dist (h s) x≤(2*T)*‖s‖ ∧
        (∀ᶠy in 𝓝 (h s),g y=0→h (y (other j)-x (other j))=y) ∧
        (∀i,p.η s (oldSlot q A i)=signals (EAC.graph (restored w t (h s))) (labels A i)) ∧
        ∀c:OldRing q A,AnalyticAt ℂ (fun z=>p.η z c) s
theorem actual_marked_disc (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(up lo:Finset (Polynomial (OldRing q A)))(nz:0∉lo):
    ∃cut:Polynomial (OldRing q A),cut≠0 ∧∃C≥0,∃r>0,
    ∀t∈ball (0:ℂ) r,t≠0→∀x∈ball (imagCenter v) (r/2),∀j:Fin 2,∀B:ℝ,2≤B→B⁻¹≤r/2→
    let E:=exp (C*scale w.a (t,x));let S:=4*B^3;let T:=2*S^2;let rad:=priorDiscRadius S lo.card
    let g:=fixedMark w A (rawSlow A L.eqn) t
    E≤B→E/r≤B→2*E/r^2≤B→B⁻¹≤‖fderiv ℂ g x (axis2 j)‖→g x=0→
    B⁻¹≤‖fixedMark w A (priorGuard A L.guard) t x‖→∀η:OldRing q A→ₐ[ℂ]ℂ,Fits A η (reading w (t,x))→
    B⁻¹≤‖cut.eval₂ η.toRingHom t‖→∃D:GraphDisc w A q t x j T g,0<rad ∧ 2*rad<1/(16*T^3) ∧
      ∀s∈closedBall (0:ℂ) (2*rad),(∀f∈up,‖D.p.poly f s‖≤S) ∧∀f∈lo,1/(2*S^(lo.card+1))≤‖D.p.poly f s‖:=by
  obtain ⟨cut,cn,cm,cmn,rm,rmp,mark⟩:=original_prior_region w _ vi A ord up lo nz
  obtain ⟨cg,cgn,rg,rgp,maint⟩:=live_on_collar hq sf.1.1 w _ vi A ord L
  obtain ⟨rd,rdp,cd,cdn,make⟩:=original_free_disc hq sf w base v vi A L ord
  let C:=cm+cg+cd
  let r:=min rm (min rd rg)
  have rp:0<r:=lt_min rmp (lt_min rdp rgp)
  have lr:r≤rm:=min_le_left ..;have ld:r≤rd:=(min_le_right ..).trans (min_le_left ..);have lg:r≤rg:=(min_le_right ..).trans (min_le_right ..)
  refine ⟨cut,cn,C,by dsimp [C];positivity,r,rp,?_⟩
  intro t ht tn x hx j B big margin E S T rad g eb e1 e2 minor hit live η fits depth
  have b1:1≤B:=by linarith
  have bp:0<B:=by linarith
  have sB:B≤S:=by
    have b3:B≤B^3:=by simpa only [pow_one] using pow_le_pow_right₀ b1 (show 1≤3 by decide)
    dsimp [S];nlinarith [pow_pos bp 3]
  have ss:0<S:=bp.trans_le sB
  have s1:1≤S:=b1.trans sB
  have inv:S⁻¹≤B⁻¹:=(inv_le_inv₀ ss bp).mpr sB
  have non:0≤scale w.a (t,x):=by unfold scale;positivity
  have bounded(c:ℝ)(le:c≤C):exp (c*scale w.a (t,x))≤E:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right le non)
  have ratios(c r':ℝ)(cC:c≤C)(rr:r≤r'):exp (c*scale w.a (t,x))/r'≤B ∧2*exp (c*scale w.a (t,x))/r'^2≤B:=by
    constructor
    · apply le_trans _ e1;gcongr;exact bounded c cC
    · apply le_trans _ e2;gcongr;exact bounded c cC
  have qr(d:ℝ)(rr:r≤d):x∈ball (imagCenter v) (d/2):=ball_subset_ball (by linarith) hx
  have guard:=maint t (ball_subset_ball lg ht) tn x (qr _ lg) B b1 (by linarith) (ratios cg rg (by dsimp [C];linarith) lg).1 live
  have dr:=ratios cd rd (by dsimp [C];linarith) ld
  obtain ⟨h,p,h0,pt,spd,on⟩:=make t (ball_subset_ball ld ht) tn x (qr _ ld) j S s1 (by linarith)
    (dr.1.trans sB) (dr.2.trans sB) (inv.trans minor) hit (fun z hz=>guard z (by simpa only [S,one_div] using hz))
  let M:GraphDisc w A q t x j T g:=⟨h,p,h0,pt,spd,on⟩
  have size:=sizes_of_prior_disc S (big.trans sB) lo.card
  refine ⟨M,size.1,size.2.1,?_⟩
  intro s hs
  have ns:‖s‖≤2*rad:=by simpa using hs
  have sl:s∈ball (0:ℂ) (1/(16*T^3)):=by rw [mem_ball,dist_zero_right];exact ns.trans_lt size.2.1
  have atp:=on s sl
  have near:dist (h s) x≤1/(4*S^(lo.card+2)):=atp.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left ns (by positivity)).trans size.2.2)
  have ix:=mark t (ball_subset_ball lr ht) tn x (qr _ lr) η fits S s1 (by linarith)
    ((bounded cm (by dsimp [C];linarith)).trans (eb.trans sB)) ((ratios cm rm (by dsimp [C];linarith) lr).1.trans sB) (inv.trans depth) (h s) near (p.η s) (atp.2.2.2.2.2.2.1)
  change (∀f∈up,‖f.eval₂ _ p.clock‖≤S) ∧∀f∈lo,_≤‖f.eval₂ _ p.clock‖;rw [pt];exact ix
end EAC.ResultI.Weighted15.Block16
end
