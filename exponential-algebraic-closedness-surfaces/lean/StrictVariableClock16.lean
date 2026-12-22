module
public import StrictDivisorFibre16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Toric16.Residue
open StrictCone StrictCone.Star16 Normal14 Toric16.Blow
variable {d n:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

def timePack (c:Vec (d+1)→ℂ) (u:Vec (d+1)→Vec n) (z:Vec (d+1)):Vec (n+1):=Fin.cons (c z) (u z)
theorem timePack_an {c:Vec (d+1)→ℂ} (ac:AnalyticAt ℂ c 0) {u:Vec (d+1)→Vec n} (au:AnalyticAt ℂ u 0):AnalyticAt ℂ (timePack c u) 0:=by
  apply analyticAt_pi_iff.mpr;intro j;cases j using Fin.cases with
  | zero=>exact ac
  | succ j=>exact analyticAt_pi_iff.mp au j

theorem lower_in_clock (c:Vec (d+1)→ℂ) (tr:∀ᶠs in 𝓝 0,c (plane s)=0) (u:Vec (d+1)→Vec n) {z:Vec n} (zy:z∈space (u∘plane)):
    plane z∈space (timePack c u):= by
  intro P hP
  let f (v:Vec n):=MvPolynomial.eval (plane v) P
  have poly:Poly f:=(poly_eval P).comp plane (fun i=>Fin.cases (Poly.c (0:ℂ)) (fun j=>Poly.x j) i)
  apply (germ_iff (u∘plane) poly).mpr _ z zy
  have t:Tendsto (plane (m:=d)) (𝓝 0) (𝓝 0):=by simpa only [plane0] using plane_an.continuousAt.tendsto
  filter_upwards [t.eventually (mem_ideal.mp hP),tr] with s eq zs
  change MvPolynomial.eval (Fin.cons (c (plane s)) (u (plane s))) P=0 at eq
  rw [zs] at eq;exact eq

theorem clock_special (fib:FiberModel V R W) (a:Row n) (c:Vec (d+1)→ℂ) (ac:AnalyticAt ℂ c 0) (tr:∀ᶠs in 𝓝 0,c (plane s)=0) (live:∀ᶠt in 𝓝 0,Torus t→c t≠0) (u:Vec (d+1)→Vec n)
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
    refine ⟨tv 0,hull_actual fib (fun i=>mul_ne_zero (zpow_ne_zero _ (tv 0)) (tv i.succ)) ?_⟩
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

end EAC.ResultI.Toric16.Residue
end
