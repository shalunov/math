module
public import StrictSpecialCone16
public import StrictGermVariety16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Toric16.Residue
open StrictCone StrictCone.Star16 Normal14 Toric16.Blow
variable {d n:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

theorem scale_frac (a:Row n) {f:Vec n→ℂ} (pf:Poly f):
    Fraction (fun x:Vec (n+1)=>f (rescale a (x 0) (Fin.tail x))):=by
  induction pf with
  | c z=>exact Fraction.of_poly (.c _)
  | x j=>
    cases int:a j with
    | ofNat b=>
      apply Fraction.of_poly
      simpa [rescale,int,Fin.tail] using (((Poly.x (0:Fin (n+1))).pow b).mul (Poly.x j.succ))
    | negSucc b=>
      refine ⟨fun x=>x j.succ,fun x=>x 0^(b+1),.x _,(Poly.x 0).pow _,fun x tor=>⟨pow_ne_zero _ (tor 0),?_⟩⟩
      change x 0^(a j)*x j.succ*x 0^(b+1)=x j.succ
      rw [int,zpow_negSucc];field_simp [tor 0]
  | add _ _ l r=>exact l.add r
  | mul _ _ l r=>exact l.mul r

def plane {m} (z:Vec m):Vec (m+1):=Fin.cons 0 z
theorem plane0 {m}:plane (0:Vec m)=0:=by ext j;cases j using Fin.cases <;> rfl
theorem plane_an {m}:AnalyticAt ℂ (plane (m:=m)) 0:=by
  apply analyticAt_pi_iff.mpr;intro j;cases j using Fin.cases with
  | zero=>exact analyticAt_const
  | succ j=>exact analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec m→_) 0 from analyticAt_id) j

def pack (u:Vec (d+1)→Vec n) (z:Vec (d+1)):Vec (n+1):=Fin.cons (z 0) (u z)
theorem pack_an {u:Vec (d+1)→Vec n} (au:AnalyticAt ℂ u 0):AnalyticAt ℂ (pack u) 0:=by
  apply analyticAt_pi_iff.mpr;intro j;cases j using Fin.cases with
  | zero=>exact analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (d+1)→_) 0 from analyticAt_id) 0
  | succ j=>exact analyticAt_pi_iff.mp au j

theorem lower_in_total (u:Vec (d+1)→Vec n) {z:Vec n} (zy:z∈space (u∘plane)):
    plane z∈space (pack u):= by
  intro P hP
  let f (v:Vec n):=MvPolynomial.eval (plane v) P
  have poly:Poly f:=(poly_eval P).comp plane (fun i=>Fin.cases (Poly.c (0:ℂ)) (fun j=>Poly.x j) i)
  apply (germ_iff (u∘plane) poly).mpr _ z zy
  have t:Tendsto (plane (m:=d)) (𝓝 0) (𝓝 0):=by simpa only [plane0] using plane_an.continuousAt.tendsto
  exact t.eventually (mem_ideal.mp hP)

theorem hull_actual (fib:FiberModel V R W) {z:Vec n} (tz:Torus z) (hz:z∈hull (Prod.snd '' W)):
    ∃p∈W,p.2=z:=by
  let s:Fin n→Bool:=fun _=>false
  have eq:flip s=id:=by ext x i;simp [s,flip]
  have h:locus W s=Prod.snd '' W:=by simp [locus,eq]
  have zc:z∈chartVar W s:=by simpa [chartVar,h] using hz
  exact (show z∈Prod.snd '' W by rw [←h];exact (actual_trace fib s tz).mp zc)

/-- A genuine Laurent chart over a divisor determines a genuine algebraic
residual variety, all of whose torus points (not just those in the small
chart) are limits of uniformly rescaled points of the original W. -/
theorem divisor_special (fib:FiberModel V R W) (a:Row n) (u:Vec (d+1)→Vec n)
    (au:AnalyticAt ℂ u 0) (nz:Torus (u 0))
    (inc:∀ᶠt in 𝓝 0,Torus t→∃p∈W,p.2=rescale a (t 0) (u t)):
    ∀q∈toric (space (u∘plane)),q.2∈initial a W:=by
  classical
  let B:=space (pack u)
  have ab:=pack_an au
  have un:∀ᶠ t in 𝓝 0,Torus (u t):=eventually_all.mpr (fun i=>(analyticAt_pi_iff.mp au i).continuousAt.eventually_ne (nz i))
  have nb:NeBot (𝓝[{t:Vec (d+1)|Torus t}]0):=mem_closure_iff_nhdsWithin_neBot.mp (Weighted15.dense_full_torus _ _)
  have here:∃t,Torus t ∧ Torus (u t) ∧ pack u t∈B:=by
    have live:∀ᶠ t in 𝓝[{t:Vec (d+1)|Torus t}]0,Torus t ∧ Torus (u t) ∧ pack u t∈B:=
      (show ∀ᶠ t in 𝓝[{t:Vec (d+1)|Torus t}]0,Torus t from self_mem_nhdsWithin).and ((un.and (nearby (pack u))).filter_mono nhdsWithin_le_nhds)
    exact live.exists
  obtain ⟨t,tor,ut,tB⟩:=here
  have dense:=torus_dense (prime (pack u) ab) tB (fun j=>Fin.cases (tor 0) ut j)
  let unpack (v:Vec (n+1)):ℂ×Vec n:=(v 0,Fin.tail v)
  have cont:Continuous unpack:=(continuous_apply _).prodMk (continuous_pi fun i=>continuous_apply _)
  have image:∀v∈B,Torus v→unpack v∈family a W:=by
    intro v vB tv
    refine ⟨tv 0,hull_actual fib (fun i=>mul_ne_zero (zpow_ne_zero _ (tv 0)) (tv i.succ)) ?_⟩
    intro f pf van
    obtain ⟨A,D,pA,pD,frac⟩:=scale_frac a pf
    have va:∀ᶠt in 𝓝 0,A (pack u t)=0:=by
      obtain ⟨P,repr⟩:=as_polynomial pA
      have aa:AnalyticAt ℂ (A∘pack u) 0:=by rw [funext repr];exact (polynomial_analytic P _).comp ab
      apply Cauchy.torus_uniqueness aa analyticAt_const
      filter_upwards [un,inc] with t ut ok tt
      obtain ⟨p,pw,hp⟩:=ok tt
      have e:rescale a (pack u t 0) (Fin.tail (pack u t))=p.2:=hp.symm
      have eq:=(frac (pack u t) (fun j=>Fin.cases (tt 0) ut j)).2
      change f (rescale a _ _)*_=A _ at eq
      rw [e,van _ ⟨p,pw,rfl⟩,zero_mul] at eq;exact eq.symm
    exact (mul_eq_zero.mp ((frac v tv).2.trans ((germ_iff (pack u) pA).mpr va _ vB))).resolve_right (frac v tv).1
  intro q qy
  refine ⟨qy.2.2,?_⟩
  have within:=dense (lower_in_total u qy.2.1)
  have subset:{v∈B|Torus v}⊆unpack ⁻¹' closure (family a W):=fun v hv=>subset_closure (image v hv.1 hv.2)
  exact (closure_minimal subset (isClosed_closure.preimage cont)) within

end EAC.ResultI.Toric16.Residue
end
