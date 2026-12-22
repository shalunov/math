module
public import StrictVariableClock16
public import StrictStarRank16
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.Toric16.Residue
open StrictCone StrictCone.Star16 Normal14
variable {k n d:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

theorem unit_root (h:Vec k→ℂ) (an:AnalyticAt ℂ h 0) (nz:h 0≠0) (a:ℤ) (na:a≠0):
    ∃g:Vec k→ℂ,AnalyticAt ℂ g 0 ∧ g 0=1 ∧ (∀t,g t≠0) ∧ ∀ᶠt in 𝓝 0,(g t)^a=h t/h 0:=by
  let v (t:Vec k):=h t/h 0
  have av:AnalyticAt ℂ v 0:=an.div analyticAt_const nz
  have vo:v 0=1:=div_self nz
  let g (t:Vec k):=Complex.exp (Complex.log (v t)/(a:ℂ))
  have ac:(a:ℂ)≠0:=by exact_mod_cast na
  have ag:AnalyticAt ℂ g 0:=((av.clog (vo ▸ Complex.one_mem_slitPlane)).div analyticAt_const ac).cexp
  refine ⟨g,ag,by simp [g,vo],fun t=>Complex.exp_ne_zero _,?_⟩
  filter_upwards [av.continuousAt.eventually_ne (vo.trans_ne one_ne_zero)] with t non
  change (Complex.exp _)^a=v t
  rw [←Complex.exp_int_mul,show (a:ℂ)*(Complex.log (v t)/(a:ℂ))=Complex.log (v t) by field_simp,Complex.exp_log non]

theorem coordinate_annihilator {Y:Set (Point n)} (j:Fin n) {c:ℂ} (nz:c≠0)
    (fix:∀p∈Y,p.2 j=c) {w:WeightCone n} (hw:w∈Trop Y):w j=0:=by
  let a:Row n:=fun i=>if i=j then 1 else 0
  have ne:a≠0:=by intro e;have h:=congrFun e j;simp [a] at h
  have unit (x:Vec n):chi a x=x j:=by simp [chi,a,apply_ite]
  have z:=character_annihilates ne nz (fun p hp=>(unit p.2).trans (fix p hp)) hw
  simpa [wt,a,ite_mul] using z

theorem max_dim {Y:Set (Point n)} (h:AtLeast Y Prod.snd d):
    ∃m≥d,AtLeast Y Prod.snd m ∧ ¬AtLeast Y Prod.snd (m+1):=by
  classical
  let S:= (Finset.range (n+1)).filter (fun v=>AtLeast Y Prod.snd v)
  have inS {v} (hy:AtLeast Y Prod.snd v):v∈S:=by
    let s:=hy.choose
    have le:v≤n:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding s
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hy⟩
  let m:=S.max' ⟨d,inS h⟩
  have mm:m∈S:=Finset.max'_mem _ _
  refine ⟨m,S.le_max' _ (inS h),(Finset.mem_filter.mp mm).2,fun next=>?_⟩
  have le:m+1≤m:=S.le_max' _ (inS next)
  omega

/-- Normalize at an arbitrary nonzero divisor order without assuming a
global algebraic choice of root: all normalized residual coordinates are
honest analytic units, one is constant, and their complete algebraic torus
model is contained in the genuine first-scale degeneration. -/
theorem normalize_residue (fib:FiberModel V R W) (a:Row n) (j:Fin n) (nzj:a j≠0)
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
  apply clock_special fib a c cv (Eventually.of_forall (fun s=>zero_mul _)) (Eventually.of_forall (fun t ht=>mul_ne_zero (ht 0) (gn _))) v av non
  filter_upwards [inc] with t ht tor;rw [norm];exact ht tor

theorem residual_rank {W Y:Set (Point (d+2))} (wc:ClosedG W) (wi:Irred W)
    (yc:ClosedG Y) (yi:Irred Y) (dim:¬AtLeast W Prod.snd (d+1)) (a:Row (d+2))
    (j:Fin (d+2)) (aj:a j≠0) {c:ℂ} (non:c≠0) (fix:∀p∈Y,p.2 j=c) (inc:∀q∈Y,q.2∈initial a W):
    ¬AtLeast Y Prod.snd d:=by
  intro too;obtain ⟨m,le,low,high⟩:=max_dim too
  obtain ⟨S,rank,cover⟩:=codim_cover dim
  have lt:=rank_drop (direction a) j (by simpa [direction] using aj) S rank cover (initial_star wc wi yc yi a inc)
    (fun _ hw=>coordinate_annihilator j non fix hw) yc yi low high
  omega
end EAC.ResultI.Toric16.Residue
end
