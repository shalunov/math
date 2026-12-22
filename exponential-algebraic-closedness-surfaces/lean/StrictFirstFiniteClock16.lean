module
public import StrictFirstSliceCollar16
public import StrictPriorGuardCollar16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 90000
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Freeze15.Rows Block16
variable {n:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)
-- A finite family of original marks costs only O(log |t|⁻¹) on a power-size slice disc.
theorem finite_clock_disc {ρ:ℝ}(rp:0<ρ)(U:Set (Vec 3))
    (control:∀p:Ring w,∃K>0,∀z∈U,z 0≠0→‖z 0‖≤1→∀s∈ball (0:ℂ) ρ,
        ‖atom w c z p s‖≤exp (K*lineLog z) ∧‖fderiv ℂ (atom w c z p) s‖≤exp (K*lineLog z))
    (hol:∀z∈U,z 0≠0→‖z 0‖≤1→∀s∈ball (0:ℂ) ρ,∀p,AnalyticAt ℂ (atom w c z p) s)
    (pol:Finset (Ring w)):
    ∃h:Ring w,h≠0 ∧∀m:ℕ,∃T>0,∀ᶠL:ℝ in atTop,∀z∈U,z 0≠0→‖z 0‖≤1→lineLog z=L→Nonempty (PlaneArc w c z)→
        exp (-(m:ℝ)*L)≤‖atom w c z h 0‖→
        ∃r>0,exp (-T*L)≤r ∧ 2*r<ρ ∧∀s∈closedBall (0:ℂ) (2*r),∀p∈pol,
          ‖atom w c z p s‖≤exp (T*L) ∧(p≠0→exp (-T*L)≤‖atom w c z p s‖):=by
  classical
  let D:=pol.erase 0
  let h:Ring w:=∏i:↥D,i.val
  have hn:h≠0:=by
    exact (Finset.prod_ne_zero_iff (s:=Finset.univ) (f:=fun i:↥D=>(i.val:Ring w))).mpr (fun i _=>Finset.ne_of_mem_erase i.property)
  refine ⟨h,hn,?_⟩;intro m
  choose K kp bd using control
  let C:ℝ:=1+(m:ℝ)+∑i:↥pol,K i.val
  have kes(i)(hi:i∈pol):K i≤C:=by
    have g:=Finset.single_le_sum (f:=fun a:↥pol=>K a.val) (fun a _=>(kp a.val).le) (Finset.mem_univ (⟨i,hi⟩:↥pol))
    change K i≤1+(m:ℝ)+∑a:↥pol,K a.val
    apply g.trans;linarith
  have sm:0≤∑i:↥pol,K i.val:=Finset.sum_nonneg fun _ _=>(kp _).le
  have cp:0<C:=by dsimp only [C];linarith
  let N:=Fintype.card (↥D)
  let T:=C*((N:ℝ)+3)+2
  have tp:0<T:=by dsimp [T];positivity
  have ll: Tendsto (fun L:ℝ=>exp (C*L)) atTop atTop:=tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop cp)
  have lsmall:∀ᶠL in atTop,(exp (C*L))⁻¹<ρ:=ll.inv_tendsto_atTop.eventually (gt_mem_nhds rp)
  have lower:=EACJensen16.eventual_absorb 16 (C*((N:ℝ)+2)) T (by dsimp [T];nlinarith)
  refine ⟨T,tp,?_⟩;filter_upwards [lsmall,lower,eventually_gt_atTop (0:ℝ)] with L rad budget lp
  intro z uz nz ts hz arc hl
  let K₀:=exp (C*L);have k0:0<K₀:=exp_pos _
  have ko:1≤K₀:=one_le_exp (mul_nonneg cp.le lp.le)
  have up(p)(hp:p∈pol)(s)(hs:s∈ball (0:ℂ) ρ):‖atom w c z p s‖≤K₀ ∧‖fderiv ℂ (atom w c z p) s‖≤K₀:=by
    have le:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (kes p hp) lp.le)
    obtain ⟨x,y⟩:=bd p z uz nz ts s hs;rw [hz] at x y
    exact ⟨x.trans le,y.trans le⟩
  obtain ⟨j⟩:=arc;have rd:=(j.read_all w c z (k:=0)).self_of_nhds.1
  have eq:atom w c z h 0=∏i:↥D,atom w c z i.val 0:=by rw [←rd];change (j.η 0) (∏i:↥D,i.val)=_;rw [map_prod];apply Finset.prod_congr rfl;intro i _;exact rd _
  have inn:K₀⁻¹≤‖∏i:↥D,atom w c z i.val 0‖:=by
    rw [←eq];apply le_trans _ hl;change (exp (C*L))⁻¹≤_;rw [←exp_neg];apply exp_le_exp.mpr;rw [←neg_mul];apply mul_le_mul_of_nonneg_right _ lp.le;dsimp only [C];linarith
  have cell:=EACJensen16.OldGrowth.guard_collar (fun i:↥D=>atom w c z i.val) 0 K₀ ko
    (fun i=>(up i.val (Finset.mem_of_mem_erase i.property) 0 (mem_ball_self rp)).1) inn (fun i s hs=>by
      have loc:=ball_subset_ball rad.le hs
      exact ⟨(hol z uz nz ts s loc _).differentiableAt,(up i.val (Finset.mem_of_mem_erase i.property) s loc).2⟩)
  let r:=1/(16*K₀^(N+2))
  have pos:0<r:=by dsimp [r];positivity
  have pw:16*K₀^(N+2)<exp (T*L):=by
    simpa only [K₀,←exp_nat_mul,Nat.cast_add,Nat.cast_ofNat,show ((N:ℝ)+2)*(C*L)=C*((N:ℝ)+2)*L by ring] using budget
  have ri:exp (-T*L)≤r:=by rw [neg_mul,exp_neg];dsimp [r];rw [one_div];exact inv_anti₀ (by positivity) pw.le
  have two:2*r≤1/(4*K₀^(N+2)):=by dsimp [r];field_simp;linarith [pow_pos k0 (N+2)]
  have shrink:2*r<K₀⁻¹:=by
    have a:K₀≤K₀^(N+2):=by simpa using pow_le_pow_right₀ ko (show 1≤N+2 by omega)
    dsimp [r];rw [←one_div K₀];apply (lt_div_iff₀ k0).mpr;field_simp;linarith
  refine ⟨r,pos,ri,shrink.trans rad,?_⟩
  intro s hs p hp;have ds:=mem_closedBall.mp hs
  have loc: s∈ball (0:ℂ) ρ:=mem_ball.mpr (ds.trans_lt (shrink.trans rad))
  refine ⟨(up p hp s loc).1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [T];nlinarith [show 0≤(N:ℝ) by positivity]) lp.le)),?_⟩
  intro pn;let i:↥D:=⟨p,Finset.mem_erase.mpr ⟨pn,hp⟩⟩
  have b:=cell s (ds.trans two) i
  apply ri.trans (le_trans _ b)
  have small:K₀^(N+1)≤K₀^(N+2):=pow_le_pow_right₀ ko (by omega)
  dsimp [r];apply one_div_le_one_div_of_le (by positivity);nlinarith [pow_pos k0 (N+2)]
end EAC.ResultI.Weighted15.Leaf16.First
end



