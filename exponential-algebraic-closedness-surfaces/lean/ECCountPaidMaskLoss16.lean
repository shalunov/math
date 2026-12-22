module
public import ECCountOffMaskFlux16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Metric MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open DepthCut
theorem scaled_cap {D L H:ℝ}(d:1≤D)(l:0≤L)(bh:|H|≤L){z:ℂ}(up:‖z‖≤exp (D*(H+1))):
    |cap (-(L+2)*D) z|≤(3*L+8)*D:=by
  have dp:=zero_lt_one.trans_le d
  have bb:|H|≤L+2:=by linarith
  have h:=(cap_envelope dp zero_le_one bb up).1
  have inv:D⁻¹≤1:=inv_le_one_of_one_le₀ d
  have ah:|cap (-(L+2)*D) z/D|≤3*L+8:=by
    calc _ = |(cap (-(L+2)*D) z/D-H)+H|:=by ring_nf
         _≤_:=abs_add_le .. 
         _≤_:=by linarith
  rw [abs_div,abs_of_pos dp] at ah
  exact (div_le_iff₀ dp).mp ah
theorem paid_mask_loss {ι:Type*}{l:Filter ι}{U T:Set Plane}{χ ψ:Plane→ℝ}
    (co:ContDiff ℝ 2 χ)(cc:HasCompactSupport χ)(nn:∀x,0≤χ x)(po:ContDiff ℝ 2 ψ)(pc:HasCompactSupport ψ)
    (pn:∀x,0≤ψ x)(one:∀x∈tsupport χ,ψ x=1)(op:IsOpen U)(mt:MeasurableSet T)(tu:T⊆U)
    (su:tsupport χ⊆T)(pu:tsupport ψ⊆T)
    (f g m:ι→Plane→ℂ)(B:∀Y,PatchBank (f Y) (regularCurve (f Y) U))(A D:ι→ℝ)
    (positive:∀ᶠY in l,0<A Y∧1≤D Y)
    (hol:∀ᶠY in l,AnalyticOnNhd ℂ (f Y) U∧AnalyticOnNhd ℂ (g Y) U∧AnalyticOnNhd ℂ (m Y) U ∧
      (∀x∈U,f Y x=0→¬f Y=ᶠ[𝓝 x]0))
    {b h L:ℝ}(bp:0≤b)(hp:0≤h)(lp:0≤L)(area:∀ᶠY in l,(B Y).area T≤ENNReal.ofReal (b*A Y))
    (upper:∀ᶠY in l,∀q∈regularCurve (f Y) U∩T,‖m Y q‖≤exp (h*A Y))
    (depth:∀ε>0,∃j:ℝ,0≤j∧∀ᶠY in l,(B Y).area (T∩depthRegion U (m Y) (exp (-j*A Y)))≤ENNReal.ofReal (ε*A Y))
    (fit:∀ᶠY in l,∀x∈regularCurve (f Y) U∩tsupport χ,|cap (-(L+2)*D Y) (g Y x)|≤(3*L+8)*D Y)
    (staticPay:∀u:ℝ,0<u→∀ᶠY in l,(B Y).darg χ (g Y) (deep (-(L+2)*D Y) (g Y) χ)≤ENNReal.ofReal (u*(A Y*D Y)))
    (movePay:∀γ:ℝ,0<γ→∀u:ℝ,0<u→∀ᶠY in l,let c:=γ/A Y;let a:=-(L+2)*D Y
      (B Y).darg (badCut χ c (m Y)) (g Y) (deep a (g Y) χ\depthRegion U (m Y) (exp (-5/c)))≤ENNReal.ofReal (u*(A Y*D Y))):
    ∀ε:ℝ,0<ε→∃d:ℝ,0<d∧∀ᶠY in l,fullTestedMass (f Y) (g Y)
      (fun x=>if ‖m Y x‖≤exp (-(d*A Y)) then ENNReal.ofReal (χ x) else 0)≤ENNReal.ofReal (ε*(A Y*D Y)):=by
  obtain ⟨K,kp,cost⟩:=bad_divisor_cost
  have k0:0≤K:=zero_le_one.trans kp
  have j0:0≤3*L+8:=by positivity
  have fee:=small_bad_cut co cc nn po pc pn one op mt (su.trans tu) su (pu.trans tu) pu
    f m B A A (hol.mono fun _ hh=>⟨hh.1,hh.2.2.1,hh.2.2.2⟩)
    (positive.mono fun _ hh=>⟨hh.1,hh.1⟩) bp hp area upper depth
  intro ε ep
  let u:=ε/(2*K+(3*L+8)+1)
  have den:0<2*K+(3*L+8)+1:=by positivity
  have up:0<u:=div_pos ep den
  obtain ⟨γ,gp,gr⟩:=fee u up
  refine ⟨4/γ,by positivity,?_⟩
  filter_upwards [gr γ gp le_rfl,movePay γ gp u up,staticPay u up,hol,fit,positive] with Y gate moving static rec bound y0
  have ap:=y0.1;have dp:=zero_lt_one.trans_le y0.2;have ad:0<A Y*D Y:=mul_pos ap dp
  let c:=γ/A Y;let a:=-(L+2)*D Y
  have cp:0<c:=div_pos gp ap
  have pay:=cost op rec.1 rec.2.2.1 rec.2.1 rec.2.2.2 (B Y) co cc (su.trans tu) nn c cp a ((3*L+8)*D Y) (mul_nonneg j0 dp.le) bound
  have scaleEq:-4/c=-(4/γ*A Y):=by dsimp [c];field_simp [gp.ne',ap.ne']
  rw [scaleEq] at pay
  let mass:=fullTestedMass (f Y) (g Y) (fun x=>if ‖m Y x‖≤exp (-(4/γ*A Y)) then ENNReal.ofReal (χ x) else 0)
  have mpi:mass≤ENNReal.ofReal (2*Real.pi)*mass:=by
    apply le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (by linarith [Real.two_le_pi]))
  refine mpi.trans (pay.trans ?_)
  calc _ ≤ ENNReal.ofReal K*(ENNReal.ofReal (u*(A Y*D Y))+ENNReal.ofReal (u*(A Y*D Y)))+
        ENNReal.ofReal ((3*L+8)*D Y)*ENNReal.ofReal (u*A Y):=by gcongr
       _=ENNReal.ofReal (((2*K+(3*L+8))*u)*(A Y*D Y)):=by
         simp (disch:=positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul];norm_num;ring
       _≤_:=by
         apply ENNReal.ofReal_le_ofReal;apply mul_le_mul_of_nonneg_right _ ad.le
         have eq:(2*K+(3*L+8)+1)*u=ε:=by unfold u;field_simp [den.ne']
         linarith
end EAC.ResultI.Weighted15.Divisor16
end
