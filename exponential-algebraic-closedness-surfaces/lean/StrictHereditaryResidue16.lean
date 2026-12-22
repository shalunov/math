module
public import StrictIntrinsicTorus16
public import StrictResidueNormalize16
public import StrictLiftedFlat16
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone StrictCone.Star16 Normal14 Toric16.Blow Residue
variable {k n d h:ℕ} {W Y:Set (Point n)} {R:Point n→Prop}
theorem hull_actual_gen (fib:Model W h) {z:Vec n} (tz:Torus z) (hz:z∈hull (Prod.snd '' W)):
    ∃p∈W,p.2=z:=by
  let s:Fin n→Bool:=fun _=>false
  have eq:flip s=id:=by ext x i;simp [s,flip]
  have h:locus W s=Prod.snd '' W:=by simp [locus,eq]
  have zc:z∈chartVar W s:=by simpa [chartVar,h] using hz
  exact (show z∈Prod.snd '' W by rw [←h];exact (actual_trace_gen fib s tz).mp zc)
theorem clock_special_gen (fib:Model W h) (a:Row n) (c:Vec (d+1)→ℂ) (ac:AnalyticAt ℂ c 0) (tr:∀ᶠs in 𝓝 0,c (plane s)=0) (live:∀ᶠt in 𝓝 0,Torus t→c t≠0) (u:Vec (d+1)→Vec n)
    (au:AnalyticAt ℂ u 0) (nz:Torus (u 0))
    (inc:∀ᶠt in 𝓝 0,Torus t→∃p∈W,p.2=rescale a (c t) (u t)):
    ∀q∈toric (space (u∘plane)),q.2∈initial a W:=by
  classical
  let B:=space (timePack c u)
  have ab:=timePack_an ac au
  have un:∀ᶠ t in 𝓝 0,Torus (u t):=eventually_all.mpr (fun i=>(analyticAt_pi_iff.mp au i).continuousAt.eventually_ne (nz i))
  have nb:NeBot (𝓝[{t:Vec (d+1)|Torus t}]0):=mem_closure_iff_nhdsWithin_neBot.mp (Weighted15.dense_full_torus _ _)
  have here:∃t,c t≠0 ∧ Torus (u t) ∧ timePack c u t∈B:=by
    have live:∀ᶠ t in 𝓝[{t:Vec (d+1)|Torus t}]0,c t≠0 ∧ Torus (u t) ∧ timePack c u t∈B:=
      (show ∀ᶠ t in 𝓝[{t:Vec (d+1)|Torus t}]0,Torus t from self_mem_nhdsWithin).and ((live.and (un.and (nearby (timePack c u)))).filter_mono nhdsWithin_le_nhds) |>.mono (fun t h=>⟨h.2.1 h.1,h.2.2⟩)
    exact live.exists
  obtain ⟨t,tor,ut,tB⟩:=here
  have dense:=torus_dense (prime (timePack c u) ab) tB (fun j=>Fin.cases tor ut j)
  let unpack (v:Vec (n+1)):ℂ×Vec n:=(v 0,Fin.tail v)
  have cont:Continuous unpack:=(continuous_apply _).prodMk (continuous_pi fun i=>continuous_apply _)
  have image:∀v∈B,Torus v→unpack v∈family a W:=by
    intro v vB tv
    refine ⟨tv 0,hull_actual_gen fib (fun i=>mul_ne_zero (zpow_ne_zero _ (tv 0)) (tv i.succ)) ?_⟩
    intro f pf van
    obtain ⟨A,D,pA,pD,frac⟩:=scale_frac a pf
    have va:∀ᶠt in 𝓝 0,A (timePack c u t)=0:=by
      obtain ⟨P,repr⟩:=as_polynomial pA
      have aa:AnalyticAt ℂ (A∘timePack c u) 0:=by rw [funext repr];exact (polynomial_analytic P _).comp ab
      apply Cauchy.torus_uniqueness aa analyticAt_const
      filter_upwards [un,inc,live] with t ut ok nz tt
      obtain ⟨p,pw,hp⟩:=ok tt
      have e:rescale a (timePack c u t 0) (Fin.tail (timePack c u t))=p.2:=hp.symm
      have eq:=(frac (timePack c u t) (fun j=>Fin.cases (nz tt) ut j)).2
      change f (rescale a _ _)*_=A _ at eq
      rw [e,van _ ⟨p,pw,rfl⟩,zero_mul] at eq;exact eq.symm
    exact (mul_eq_zero.mp ((frac v tv).2.trans ((germ_iff (timePack c u) pA).mpr va _ vB))).resolve_right (frac v tv).1
  intro q qy
  refine ⟨qy.2.2,?_⟩
  have within:=dense (lower_in_clock c tr u qy.2.1)
  have subset:{v∈B|Torus v}⊆unpack ⁻¹' closure (family a W):=fun v hv=>subset_closure (image v hv.1 hv.2)
  exact (closure_minimal subset (isClosed_closure.preimage cont)) within
theorem normalize_residue_gen (fib:Model W h) (a:Row n) (j:Fin n) (nzj:a j≠0)
    (u:Vec (k+1)→Vec n) (au:AnalyticAt ℂ u 0) (nz:Torus (u 0))
    (inc:∀ᶠ t in 𝓝 0,Torus t→∃p∈W,p.2=rescale a (t 0) (u t)):
    ∃g:Vec k→ℂ,AnalyticAt ℂ g 0 ∧ g 0=1 ∧ (∀t,g t≠0) ∧
    ∃v:Vec k→Vec n,AnalyticAt ℂ v 0 ∧ (∀z i,v z i=g z^(-(a i))*u (plane z) i) ∧
      ClosedG (toric (space v)) ∧ Irred (toric (space v)) ∧ (∀p∈toric (space v),p.2 j=u 0 j) ∧
      (∀p∈toric (space v),p.2∈initial a W) ∧ (∀ᶠz in 𝓝 0,(0,v z)∈toric (space v)):=by
  obtain ⟨g,ag,go,gn,root⟩:=unit_root (fun t=>u t j) (analyticAt_pi_iff.mp au j) (nz j) (a j) nzj
  let c (t:Vec (k+1)):=t 0*g t
  let v (t:Vec (k+1)) (i:Fin n):=g t^(-(a i))*u t i
  have av:AnalyticAt ℂ v 0:=analyticAt_pi_iff.mpr (fun i=>(ag.fun_zpow (gn _)).mul (analyticAt_pi_iff.mp au i))
  have cv:AnalyticAt ℂ c 0:=(analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (k+1)→_) 0 from analyticAt_id) 0).mul ag
  have norm (t:Vec (k+1)):rescale a (c t) (v t)=rescale a (t 0) (u t):=by
    ext i;change (t 0*g t)^(a i)*(g t^(-(a i))*u t i)=_
    rw [mul_zpow,zpow_neg,←mul_assoc,mul_assoc (t 0^a i),mul_inv_cancel₀ (zpow_ne_zero _ (gn _)),mul_one];rfl
  have tailv:AnalyticAt ℂ (v∘plane) 0:=AnalyticAt.comp (f:=plane) (plane0.symm ▸ av) plane_an
  have tailg:AnalyticAt ℂ (g∘plane) 0:=AnalyticAt.comp (f:=plane) (plane0.symm ▸ ag) plane_an
  have non:Torus (v 0):=fun i=>mul_ne_zero (zpow_ne_zero _ (gn _)) (nz i)
  obtain ⟨closed,irre,_,near⟩:=germ_toric (v∘plane) tailv (by simpa only [Function.comp_apply,plane0] using non)
  refine ⟨g∘plane,tailg,by simpa only [Function.comp_apply,plane0] using go,fun _=>gn _,v∘plane,tailv,fun _ _=>rfl,closed,irre,?_,?_,near⟩
  · intro p hp
    apply sub_eq_zero.mp
    apply (germ_iff (v∘plane) ((Poly.x j).sub (Poly.c (u 0 j)))).mpr _ p.2 hp.2.1
    have t:Tendsto (plane (m:=k)) (𝓝 0) (𝓝 0):=by simpa only [plane0] using plane_an.continuousAt.tendsto
    filter_upwards [t.eventually root] with z hz
    change g (plane z)^(-(a j))*u (plane z) j-u 0 j=0
    rw [zpow_neg,hz];have nz':u (plane z) j≠0:=by intro no;rw [no,zero_div] at hz;exact zpow_ne_zero _ (gn _) hz
    field_simp [nz',nz j] <;> ring
  apply clock_special_gen fib a c cv (Eventually.of_forall (fun s=>zero_mul _)) (Eventually.of_forall (fun t ht=>mul_ne_zero (ht 0) (gn _))) v av non
  filter_upwards [inc] with t ht tor;rw [norm];exact ht tor

/-- The inductive finite collection of planes descends to every normalized
residue, dropping *each* active rank by one. The ambient codimension of the
residue is unrestricted. -/
theorem residual_planes (a:WeightCone n) (j:Fin n) (aj:a j≠0)
    (S:Finset (Submodule ℝ (WeightCone n))) (rank:∀L∈S,finrank ℝ L≤d+1)
    (cover:∀x∈Trop W,∃L∈S,x∈L)
    (star:∀w∈Trop Y,∀ᶠ t:ℝ in atTop,t•a+w∈Trop W) (flat:∀w∈Trop Y,w j=0):
    ∃T:Finset (Submodule ℝ (WeightCone n)),(∀L∈T,finrank ℝ L≤d) ∧ ∀x∈Trop Y,∃L∈T,x∈L:=by
  classical
  let C:=LinearMap.ker (LinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℝ) j)
  let T:=(S.filter (fun L=>a∈L)).image (fun L=>L⊓C)
  refine ⟨T,?_,?_⟩
  · intro L hL
    obtain ⟨M,hm,rfl⟩:=Finset.mem_image.mp hL
    obtain ⟨ms,am⟩:=Finset.mem_filter.mp hm
    have lt:M⊓C<M:=lt_of_le_of_ne inf_le_left (by
      intro eq
      have ha:a∈M⊓C:=eq.symm ▸ am
      exact aj ha.2)
    exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le (rank M ms))
  intro w hw
  obtain ⟨M,ms,ma,mw⟩:=line_plane ((star w hw).mono (fun t ht=>cover _ ht))
  exact ⟨_,Finset.mem_image.mpr ⟨M,Finset.mem_filter.mpr ⟨ms,ma⟩,rfl⟩,mw,flat _ hw⟩

theorem normalized_bound (M:Model W (d+1)) (yc:ClosedG Y) (yi:Irred Y)
    (a:Row n) (j:Fin n) (nz:a j≠0) {c:ℂ} (nc:c≠0) (fix:∀p∈Y,p.2 j=c)
    (initials:∀q∈Y,q.2∈initial a W)
    (S:Finset (Submodule ℝ (WeightCone n))) (rank:∀L∈S,finrank ℝ L≤d+1)
    (cover:∀x∈Trop W,∃L∈S,x∈L):
    (¬AtLeast Y Prod.snd (d+1)) ∧ ∃T:Finset (Submodule ℝ (WeightCone n)),
       (∀L∈T,finrank ℝ L≤d) ∧ ∀x∈Trop Y,∃L∈T,x∈L:=by
  have star:=initial_star M.closed M.irred yc yi a initials
  have flat:(∀w∈Trop Y,w j=0):=fun w hw=>coordinate_annihilator j nc fix hw
  have non:direction a j≠0:=by simpa [direction] using nz
  refine ⟨?_,residual_planes _ j non S rank cover star flat⟩
  intro high
  obtain ⟨m,le,lo,ub⟩:=max_dim high
  have small:=rank_drop _ j non S rank cover star flat yc yi lo ub
  omega
end EAC.ResultI.Toric16.General16
end
