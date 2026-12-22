module
public import StrictTraceLocalReturn16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial MeasureTheory Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14 Return14 Toric16 Toric16.FiniteAtlas Toric16.General16
variable {d n:ℕ} {W:Set (Point n)}
theorem pays (M:Model W (d+1)) (D:Presentation (affine W) (d+1))
    (P:Matrix (Fin (d+1)) (Fin n) ℂ) (B:Finset (Charts D)) (K:Charts D→Set (E d))
    (small:∀c,K c ⊆ closedBall 0 c.rad)
    (cov:compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' K c)
    (e:ℝ) (ep:0<e):
    ∀ᵐ y:E d,0<‖traceFlux (baseCut D.L e) D.p D.Z P y‖→∃i:↥B,∃t∈K i.val ∩ active i.val,
      i.val.base D.projection t = y ∧ ‖(fderiv ℂ (i.val.base D.projection) t).det‖^2*
        ‖traceFlux (baseCut D.L e) D.p D.Z P y‖≤(D.p.natDegree:ℝ)*‖pullFlux P i.val e t‖:=by
  have lifted:=regular_lifts_shrink M D.projection D.proj_an B K small cov
  filter_upwards [lifted] with y covers pos
  let ψ:=baseCut D.L e
  have hit:y∈tsupport ψ:=by
    by_contra outside;apply pos.ne'
    have eq:fderiv ℝ ψ y=0:=fderiv_of_notMem_tsupport ℝ outside
    simp [traceFlux,dZ,ψ,show fderiv ℝ (baseCut D.L e) y=0 from eq]
  have good:=cut_supported D.L ep hit
  let F(z:ℂ):=testedFlux ψ P (coordsAlong D.Z (rootSheet D.p y z)) y
  have total:traceFlux ψ D.p D.Z P y=∑z∈roots D.p y,F z:=traceFlux_fibres .. 
  have card:(roots D.p y).card≤D.p.natDegree:=(Multiset.toFinset_card_le _).trans ((spec D.p y).card_roots'.trans_eq (D.mon.natDegree_map _))
  obtain ⟨z,rz,est⟩:=paying_root _ _ card F (total ▸ pos)
  have rt: (spec D.p y).eval z=0:=(mem_roots (show spec D.p y≠0 from (D.mon.map _).ne_zero)).mp (Multiset.mem_toFinset.mp rz)
  obtain ⟨_,nz,vs,proj,pr⟩:=D.full y good.1 z rt
  let v:Vec n:=fun i=>D.Z i (y,z)
  obtain ⟨p,vp,pv⟩:=of_tmem M (fun i=>(nz i).2) vs
  obtain ⟨c,mem,t,tk,tor,ct,dj⟩:=covers p vp (pv ▸ proj)
  have ein:c.base D.projection t=y:=by change D.projection (c.orig t)=y;rw [ct,pv];exact proj
  have ri:D.root (c.orig t)=z:=by rw [ct,pv];exact pr
  have ac:t∈active c:=⟨closedBall_subset_ball (by linarith [c.positive]) (small c tk),tor,dj⟩
  refine ⟨⟨c,mem⟩,t,⟨tk,ac⟩,ein,?_⟩
  have pe:=pullFlux_value c P e ep ac (ein ▸ good)
  change pullFlux P c e t=_ at pe
  have pe':pullFlux P c e t=(‖(fderiv ℂ (c.base D.projection) t).det‖^2:ℝ)*F z:=by
    simpa only [ein,ri,F,ψ] using pe
  rw [pe',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖(fderiv ℂ (c.base D.projection) t).det‖^2 * ‖traceFlux ψ D.p D.Z P y‖≤_
  rw [total];calc
    _≤‖(fderiv ℂ (c.base D.projection) t).det‖^2*((D.p.natDegree:ℝ)*‖F z‖):=mul_le_mul_of_nonneg_left est (sq_nonneg _)
    _=_:=by ring

/-- A nonzero logarithmic volume on an actual irreducible W produces a
genuine one-divisor residue. Uses no global smooth compactification, proper
modification, degree of an alteration, residue hypothesis, or tropical fan. -/
theorem actual_one_face (M:Model W (d+1)) (P:Matrix (Fin (d+1)) (Fin n) ℂ) (live:Live W P):
    OneFace W P:=by
  classical
  by_contra no
  let A:=affine W
  have av:ClosedPrime A:=chart_prime_gen M _
  have low:AtLeast A id (d+1):=(chart_lower M.closed _).mpr M.codim.1
  have high:¬AtLeast A id ((d+1)+1):=fun h=>M.codim.2 ((chart_lower M.closed _).mp h)
  obtain ⟨w,wm⟩:=M.irred.1
  obtain ⟨D⟩:=presentation_of_normalization A av ⟨w.2,tmem ⟨w,wm,rfl⟩,M.closed.1 _ wm⟩ low high
  obtain ⟨g,ag,tg,inside,vol⟩:=live
  obtain ⟨x,xu,pos⟩:=actual_positive_sheet D av high P g ag tg (inside.mono fun _ ht=>tmem ht) vol
  have reg:finiteReg D.p D.Z (unramified D.L):=fun y hy z hz=>⟨(D.full y hy.1 z hz).1,(D.full y hy.1 z hz).2.1⟩
  apply cutoff_contradiction D.p D.mon D.degree D.Z P D.L reg xu pos
  choose K nb comp small estimates using core_error (D:=D) M P no
  obtain ⟨B,cov⟩:=global_signed_shrink M (tests D) (tests_poly D) (tests_live M D) K nb comp
    (fun c=>(small c).trans (closedBall_subset_ball (by linarith [c.positive])))
  let S (i:↥B):=K i.val ∩ active i.val
  have ms(i:↥B):MeasurableSet (S i):=(comp _).measurableSet.inter (active_open _).measurableSet
  have est(i:↥B):=estimates i.val (S i) inter_subset_left (ms i)
  have lim:Tendsto (fun e:ℝ=>(D.p.natDegree:ℝ)*∑i:↥B,∫t in S i,‖pullFlux P i.val e t‖) (𝓝[>] 0) (𝓝 0):=by
    simpa only [Finset.sum_const_zero,mul_zero] using (tendsto_finsetSum Finset.univ (fun i _=>(est i).2)).const_mul (D.p.natDegree:ℝ)
  apply squeeze_zero' (.of_forall fun _=>integral_nonneg fun _=>norm_nonneg _) _ lim
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),eventually_all.mpr fun i=>(est i).1] with e ep it
  apply upper_area_real S ms (fun i=>i.val.base D.projection) (fun i t ht=>(base_analytic i.val ht.2.1 ht.2.2.1).differentiableAt)
    (fun y=>‖traceFlux (baseCut D.L e) D.p D.Z P y‖) (fun _=>norm_nonneg _) (global_trace_stokes D.p D.mon D.degree D.Z P D.L reg ep).2.1.norm
    (D.p.natDegree:ℝ) (Nat.cast_nonneg _) (fun i=>pullFlux P i.val e) it
    (fun i t ht=>((jcont i.val ht.2.1 ht.2.2.1).norm.pow 2).continuousWithinAt)
    (fun i t ht=>(flux_cont i.val P e ht.2).continuousWithinAt)
    (fun _ _ h=>h.2.2.2) (pays M D P B K small cov e ep)
end EAC.ResultI.StrictCone.Trace16
end
