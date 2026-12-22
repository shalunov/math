module
public import StrictZeroCharts16
public import StrictProperTorus16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Kummer Normal14 StrictCone Newton Return14 EAC.ResultI.Toric16.Cauchy
variable {n:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

theorem finite_eqns (S:Set (Vec n)):
    ∃L:Finset (BP n), (∀P∈L,P≠0) ∧ ∀z,z∈hull S ↔ ∀P∈L,polyfn P z=0:=by
  classical
  obtain ⟨T,hT⟩:=(annIdeal S).fg_of_isNoetherianRing
  refine ⟨T.erase 0,fun P h=> (Finset.mem_erase.mp h).1,fun z=>⟨?_,?_⟩⟩
  · intro hz P hP
    apply hz (polyfn P) (poly_eval P)
    have h:P∈annIdeal S:=by rw [←hT];exact Ideal.subset_span (Finset.mem_of_mem_erase hP)
    exact h
  intro h f hf van
  obtain ⟨P,hP⟩:=as_polynomial hf
  rw [hP]
  have le:annIdeal S≤RingHom.ker (MvPolynomial.eval z):=by
    rw [←hT,Ideal.span_le];intro Q hQ
    by_cases q:Q=0
    · simp [q]
    exact h Q (Finset.mem_erase.mpr ⟨q,hQ⟩)
  exact le (show P∈annIdeal S from fun y hy=>(hP y).symm.trans (van y hy))

structure RealPatch (W:Set (Point n)) (s:Fin n→Bool) (p:Vec n) where
  d:ℕ
  le:d≤n
  g:Vec d→Vec n
  center:g 0=p
  analytic:AnalyticAt ℂ g 0
  into:∀ᶠz in 𝓝 0,g z∈chartVar W s
  marks:∀j,IsMonomial (fun z=>g z j)

theorem RealPatch.on_torus {s} {p} (c:RealPatch W s p) (fib:FiberModel V R W):
    ∀ᶠ t in 𝓝 0,Torus t → ∃w∈W,w.2=flip s (c.g t):=by
  have nz:=eventually_all.mpr (fun i=>mon_nonzero _ (c.marks i))
  filter_upwards [c.into,nz] with t into z tor
  obtain ⟨b,⟨w,hw,rfl⟩,e⟩:=(actual_trace fib s (fun i=>z i tor)).mp into
  exact ⟨w,hw,(flip_twice s w.2).symm.trans (congrArg (flip s) e)⟩

theorem real_lifts (fib:FiberModel V R W) (s:Fin n→Bool) (p:Vec n) {I:Type}
    (F:Ultrafilter I) (x:I→Vec n) (xp:Tendsto x F (𝓝 p)) (live:∀ᶠi in F,x i∈locus W s):
    ∃c:RealPatch W s p,∃v:I→Vec c.d,Tendsto v F (𝓝 0) ∧ (c.g∘v)=ᶠ[F]x:=by
  classical
  obtain ⟨L,non,define⟩:=finite_eqns (locus W s)
  let E (j:L):BP n:=j.1
  let M (j:Fin n):BP n:=MvPolynomial.X j
  have equations:=live.mono (fun i hi j=>(define (x i)).mp (to_hull hi) (E j) j.2)
  have units:=live.mono (fun i hi (j:Fin n)=>show polyfn (M j) (x i)≠0 by simpa [polyfn,M] using torus_locus fib.closed s hi j)
  obtain ⟨d,le,h,h0,ah,into,mon,v,vt,ve⟩:=zero_charts E M (fun j=>non j.1 j.2) (fun j=>MvPolynomial.X_ne_zero _) p F x xp equations units
  refine ⟨⟨d,le,h,h0,ah,?_,?_⟩,v,vt,ve⟩
  · exact into.mono (fun t ht=>(define (h t)).mpr (fun P hP=>ht ⟨P,hP⟩))
  intro j;simpa [Function.comp_def,polyfn,M] using mon j

/-- Finitely many genuine analytic parametrizations into the affine model of
the compactified W cover its torus trace near every point, even after
arbitrary independent shrinking. All torus coordinates are monomial units. -/
theorem cover_real (fib:FiberModel V R W) (s:Fin n→Bool) (p:Vec n)
    (U:(c:RealPatch W s p)→Set (Vec c.d)) (nb:∀c,U c∈𝓝 0):
    ∃T:Finset (RealPatch W s p),(⋃c∈T,c.g '' U c)∈𝓝[locus W s] p:=by
  apply finite_neighborhood_bank;intro F le
  obtain ⟨c,v,vt,h⟩:=real_lifts fib s p F id (le.trans nhdsWithin_le_nhds) (le self_mem_nhdsWithin)
  refine ⟨c,?_⟩
  filter_upwards [vt.eventually (nb c),h] with x mem eq;exact ⟨v x,mem,eq⟩
end EAC.ResultI.Toric16.Blow
end
