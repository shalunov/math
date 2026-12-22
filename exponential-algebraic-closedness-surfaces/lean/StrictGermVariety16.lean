module
public import StrictZeroCharts16
public import StrictActualBoundary16
public import StrictGermFiberRank15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Residue
open StrictCone Normal14 Toric16.Blow
variable {d n:ℕ}

def ideal (g:Vec d→Vec n):Ideal (BP n):=torusGermIdeal (𝓝 0) (fun t=>(0,g t))
def space (g:Vec d→Vec n):Set (Vec n):={z|∀P∈ideal g,eval z P=0}
theorem mem_ideal {g:Vec d→Vec n} {P:BP n}:P∈ideal g ↔ ∀ᶠ x in 𝓝 0,eval (g x) P=0:=mem_torusGermIdeal ..

theorem nearby (g:Vec d→Vec n):∀ᶠ x in 𝓝 0,g x∈space g:=by
  classical
  obtain ⟨T,e⟩:=(ideal g).fg_of_isNoetherianRing
  have near (P:T):∀ᶠ t in 𝓝 0,eval (g t) P.val=0:=mem_ideal.mp (e ▸ Ideal.subset_span P.property)
  filter_upwards [eventually_all.mpr near] with t ht
  change ideal g≤RingHom.ker (eval (g t))
  rw [←e,Ideal.span_le];intro Q hQ;exact ht ⟨Q,hQ⟩
theorem germ_iff (g:Vec d→Vec n) {f:Vec n→ℂ} (poly:Poly f):
    (∀x∈space g,f x=0) ↔ ∀ᶠt in 𝓝 0,f (g t)=0:=by
  refine ⟨fun h=>(nearby g).mono (fun t ht=>h _ ht),?_⟩;intro h x hx
  obtain ⟨P,Pf⟩:=as_polynomial poly
  exact (Pf x).trans (hx P (mem_ideal.mpr (h.mono (fun t eq=>(Pf _).symm.trans eq))))
theorem prime (g:Vec d→Vec n) (an:AnalyticAt ℂ g 0):ClosedPrime (space g):=by
  refine ⟨⟨_,(nearby g).self_of_nhds⟩,?_,?_⟩
  · intro z test P hP;exact test _ (poly_eval P) (fun x hx=>hx P hP)
  intro f h af ah zero
  obtain ⟨P,hP⟩:=as_polynomial af;obtain ⟨Q,hQ⟩:=as_polynomial ah
  have anf:AnalyticAt ℂ (f∘g) 0:=by rw [funext hP];exact (polynomial_analytic P _).comp an
  have anh:AnalyticAt ℂ (h∘g) 0:=by rw [funext hQ];exact (polynomial_analytic Q _).comp an
  obtain l|r:=Cauchy.germ_domain anf anh ((nearby g).mono (fun t ht=>zero _ ht))
  · exact Or.inl ((germ_iff g af).mpr l)
  exact Or.inr ((germ_iff g ah).mpr r)

def toric (S:Set (Vec n)):Set (Point n):={q|q.1=0 ∧ q.2∈S ∧ Torus q.2}
theorem toric_closed {S:Set (Vec n)} (closed:hull S ⊆ S):ClosedG (toric S):=by
  refine ⟨fun q h=>h.2.2,fun q tq tests=>⟨?_,?_,tq⟩⟩
  · funext j;exact tests (fun x=>x (.inl j)) (.x _) (fun p hp=>congrFun hp.1 j)
  apply closed;intro f pf van
  exact tests (f∘(fun x:Coord n→ℂ=>x∘Sum.inr)) (pf.comp (fun x:Coord n→ℂ=>x∘Sum.inr) (fun j=>Poly.x (Sum.inr j))) (fun p hp=>van _ hp.2.1)

theorem toric_prime {S:Set (Vec n)} (pr:ClosedPrime S) (pt:∃z∈S,Torus z):Irred (toric S):=by
  obtain ⟨z,zs,zt⟩:=pt
  have dense:=torus_dense pr zs zt
  let put (x:Vec n):Coord n→ℂ:=Sum.elim 0 x
  have pp (j:Coord n):Poly (fun x:Vec n=>put x j):=by cases j with | inl i=>exact .c 0 | inr i=>exact .x i
  refine ⟨⟨(0,z),rfl,zs,zt⟩,?_⟩;intro f h af ah zero
  let F:=f∘put;let H:=h∘put
  have aF:Poly F:=af.comp _ pp;have aH:Poly H:=ah.comp _ pp
  obtain ⟨P,ev⟩:=as_polynomial (aF.mul aH)
  have clo:IsClosed {x:Vec n|F x*H x=0}:=by
    have ct:Continuous (fun x=>F x*H x):=by rw [show (fun x=>F x*H x)=_ from funext ev];exact continuous_iff_continuousAt.mpr fun _=>(polynomial_analytic P _).continuousAt
    exact isClosed_eq ct continuous_const
  have whole:=closure_minimal (t:={x:Vec n|F x*H x=0}) (s:={z∈S|Torus z})
    (fun x hx=>zero (0,x) ⟨rfl,hx.1,hx.2⟩) clo
  obtain l|r:=pr.2.2 F H aF aH (fun x hx=>whole (dense hx))
  · left;rintro ⟨v,y⟩ ⟨rfl,hy,_⟩;exact l y hy
  right;rintro ⟨v,y⟩ ⟨rfl,hy,_⟩;exact r y hy

theorem germ_toric (g:Vec d→Vec n) (an:AnalyticAt ℂ g 0) (live:Torus (g 0)):
    ClosedG (toric (space g)) ∧ Irred (toric (space g)) ∧ IsCompact (compactify (Prod.snd '' toric (space g))) ∧
      ∀ᶠt in 𝓝 0,(0,g t)∈toric (space g):=by
  have pr:=prime g an
  refine ⟨toric_closed (fun z hz=>pr.2.1 z hz),toric_prime pr ⟨_,(nearby g).self_of_nhds,live⟩,compactify_compact _,?_⟩
  filter_upwards [nearby g,eventually_all.mpr (fun j=>(analyticAt_pi_iff.mp an j).continuousAt.eventually_ne (live j))] with z mem tor
  exact ⟨rfl,mem,tor⟩
end EAC.ResultI.Toric16.Residue
end
