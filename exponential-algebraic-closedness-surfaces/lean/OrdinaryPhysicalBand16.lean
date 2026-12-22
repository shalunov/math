module
public import OrdinaryTestRadius16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Normal14 Toric16.General16
variable {d n e:ℕ} {W:Set (Point n)} {B:Rows d n}
theorem true_member (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (v:Vec d) (tor:Torus v) (Y:Fin h.m.natDegree→Vec n)
    (data:FibreData h v Y) (j:Fin h.m.natDegree):∃p∈W,p.2=Y j ∧ monMap B p.2=v:=by
  have g:Y j∈range Y:=⟨j,rfl⟩
  rw [data.2.1] at g
  have base:monMap B (Y j)=v:=(funext fun i=>(eval_plain B pos _ i).symm).trans g.2
  obtain ⟨p,pw,py⟩:=(chart0_trace m (tor_of_plain pos ih _ ((congrFun base ih) ▸ tor ih))).mp g.1
  exact ⟨p,pw,py,py ▸ base⟩

theorem actual_bound (m:Model W e) (C:ℝ) (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖)) (cp:0<C)
    (K:Set (WeightCone d)) (ck:IsCompact K) (a:Fin n→ℕ) (b:ℝ) (bp:0<b):
    ∃H:ℝ,∀p∈W,b • logvec (monMap B p.2)∈K→‖observed a p.2‖≤H:=by
  obtain ⟨D,bd⟩:=ck.isBounded.exists_norm_le
  let R:=C*(1+D/b)
  let f:=fun u:WeightCone n=>Real.exp (probe a u)
  have cf:Continuous f:=by unfold f probe wt;fun_prop
  obtain ⟨H,bound⟩:=((isCompact_closedBall (0:WeightCone n) R).image cf).isBounded.exists_norm_le
  refine ⟨H,fun p hp hk=>?_⟩
  have hv:=bd _ hk;rw [norm_smul,Real.norm_eq_abs,abs_of_pos bp] at hv
  have norm:‖logvec p.2‖≤R:=(proper _ hp).trans (mul_le_mul_of_nonneg_left (add_le_add_right ((le_div_iff₀ bp).mpr (by simpa only [mul_comm] using hv)) _) cp.le)
  have val:f (logvec p.2)=‖observed a p.2‖:=by
    rw [observed_chi];change Real.exp (wt _ (logvec p.2))=_
    rw [←log_chi _ _ (m.closed.1 _ hp)];exact Real.exp_log (norm_pos_iff.mpr (mon_torus (fun _:Fin 1=>fun i=>(a i:ℤ)) (m.closed.1 _ hp) 0))
  simpa only [val,Real.norm_eq_abs,abs_norm] using bound _ ⟨_,mem_closedBall_zero_iff.mpr norm,rfl⟩

/-- Honest uniform upper/lower bounds for the *original* resultant presentation
on an entire compact base region, away only from its known algebraic
discriminant. The normalized tested characteristic polynomial has no zeros
or poles near the selected output radius, not just on the real ray. -/
theorem physical_band (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (C:ℝ) (cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (K:Set (WeightCone d)) (compact:IsCompact K) (a:Fin n→ℕ) (s:ℝ)
    (avoid:∀z∈Trop W,realRows B z∈K→probe a z≠s):
    ∃δ:ℝ,0<δ ∧ ∀b:ℝ,0<b→b<δ→b*Real.log 2<δ→∀u:ℂ,u≠0→b*Real.log ‖u‖=s→
    ∃L H:ℝ,0<L ∧ ∀v:Vec d,Torus v→b • logvec v∈K→MvPolynomial.eval v h.D≠0→
      let p:=spec (observant h a) v
      L*‖p.coeff h.m.natDegree‖≤‖p.eval u‖ ∧ ‖p.eval u‖≤H*‖p.coeff h.m.natDegree‖:=by
  obtain ⟨δ,dp,gap⟩:=compact_gap m.closed C cp proper K compact a s avoid
  refine ⟨δ,dp,fun b bp bd bm u un us=>?_⟩
  obtain ⟨T,bound⟩:=actual_bound m C proper cp K compact a b bp
  refine ⟨(‖u‖/2)^h.m.natDegree,(‖u‖+T)^h.m.natDegree,pow_pos (div_pos (norm_pos_iff.mpr un) (by norm_num)) _,fun v vt vk good=>?_⟩
  obtain ⟨Y,yi,yr,marks⟩:=observed_fibre h v good
  obtain ⟨lc,lcn,eq⟩:=marks a
  have ev (j):‖u‖/2≤‖u-observed a (Y j)‖ ∧ ‖u-observed a (Y j)‖≤‖u‖+T:=by
    obtain ⟨p,pw,py,pv⟩:=true_member m pos ih h v vt Y ⟨yi,yr,marks⟩ j
    rw [←py];have region:=pv ▸ vk
    have nz:observed a p.2≠0:=by rw [observed_chi];exact mon_torus (fun _:Fin 1=>fun i=>(a i:ℤ)) (m.closed.1 _ pw) 0
    have sep:=gap_implies_separated bp bm u _ un nz us (gap b bp bd p pw region)
    have val:‖u‖≤2*‖u-observed a p.2‖:=(le_max_left ..).trans (far_bounds u _ sep).1
    exact ⟨by linarith,(norm_sub_le ..).trans (add_le_add_right (bound p pw region) _)⟩
  dsimp only
  simp only [eq,coeff_C_mul,bank_full,mul_one,eval_mul,eval_C,norm_mul]
  simp only [bankPoly,eval_prod,eval_sub,eval_C,eval_X,norm_prod]
  constructor
  · rw [mul_comm _ ‖lc‖];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun (i:Fin h.m.natDegree) _=>by positivity : ∀i∈Finset.univ,0≤‖u‖/2) (fun i _=>(ev i).1))
  rw [mul_comm _ ‖lc‖];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>norm_nonneg (u-observed a (Y i))) (fun i _=>(ev i).2))
end EAC.ResultI.StrictCone.Newton16
end
