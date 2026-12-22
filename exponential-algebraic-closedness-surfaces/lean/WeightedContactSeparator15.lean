module
public import WeightedSoftmaxDetect15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def ActiveProjection (S:Set (Vec n)) (P:Fin 2→BP n) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):Prop:=
  ∃f:Vec n→ℝ,Smooth (fun x=>(f x:ℂ)) ∧ HasCompactSupport f ∧ (∀x,0≤f x) ∧
    0<(wallCurrent S (fun x i=>eval x (P i)) emptyRows emptyRows (fun x=>(f x:ℂ)) A B).re

theorem pair_test_or_separator {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    (dom:Dominant S (fun x=>![(A i-A j) x,(B k-B l) x])):
    ActiveProjection S (edgePolys A B i j k l) A B ∨
    ∃f:BP n,(∃z∈S,eval z f≠0) ∧ ∀z∈S,leadingFace A i j z→leadingFace B k l z→eval z f=0:=by
  let P:=edgePolys A B i j k l;let π:=fun x:Vec n=>fun s=>eval x (P s)
  have same:π=(fun x=>![(A i-A j) x,(B k-B l) x]):=by funext x s;fin_cases s <;>simp [π,P,edgePolys]
  have hd:Dominant S π:=same ▸ dom
  obtain ⟨D,dn,branch⟩:=generic_contact_sheet S pr up A B i j k l dom
  obtain ⟨G,gn,_,atlas⟩:=prescribed_projection_atlas S pr up P hd
  let f:=aeval P (D*G)
  have fe (z:Vec n):eval z f=eval (π z) (D*G):=comp_aeval_apply P (aeval z) _
  have nf:∃z∈S,eval z f≠0:=by
    by_contra! no;apply mul_ne_zero dn gn;apply MvPolynomial.funext;intro u
    exact (hd _ (poly_eval _) (fun x hx=>(fe x).symm.trans (no x hx)) u).trans (map_zero _).symm
  by_cases none:ActiveProjection S P A B
  · exact Or.inl none
  right;refine ⟨f,nf,?_⟩
  intro x xs fa fb;by_contra hh
  have nz:eval (π x) D*eval (π x) G≠0:=by simpa only [fe,map_mul] using hh
  let u:Fin 2→ℝ:=fun r=>(π x r).re
  have r:realBase u=π x:=by
    funext s;apply Complex.ext
    · rfl
    · change 0=(π x s).im;rw [same];fin_cases s <;>simp [Complex.sub_im,fa.1,fb.1]
  obtain ⟨g,eq,ag,inside,ge⟩:=branch x xs fa fb (left_ne_zero_of_mul nz)
  have af:∀ᶠv in 𝓝 (realBase u),Nonempty (FiberFrame S π v):=by
    have h:eval (realBase u) G≠0:=r ▸ right_ne_zero_of_mul nz
    exact (G.continuous_eval.continuousAt.eventually_ne h).mono fun v hv=>atlas v hv
  exact none (softmax_detects_sheet pr up A B i j k l u g ag inside af (ge.mono fun _ h=>h.1) (ge.mono fun _ h=>h.2) hd)

/-- Without accepting a nondensity certificate, absence of a positive
test in every dominant pair projection PRODUCES one separating polynomial
for all good contacts. -/
theorem faces_test_or_separator {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):
    (∃i j k l,Dominant S (fun x=>![(A i-A j) x,(B k-B l) x]) ∧ ActiveProjection S (edgePolys A B i j k l) A B) ∨
      ∃f:BP n,(∃x∈S,eval x f≠0) ∧ ∀x∈goodContacts S A B,eval x f=0:=by
  let K:Type _:={s:(I×I)×(J×J)//Dominant S (fun x=>![(A s.1.1-A s.1.2) x,(B s.2.1-B s.2.2) x])}
  by_cases yes:∃i j k l,Dominant S (fun x=>![(A i-A j) x,(B k-B l) x]) ∧ ActiveProjection S (edgePolys A B i j k l) A B
  · exact Or.inl yes
  right
  have one (s:K):∃f:BP n,(∃z∈S,eval z f≠0) ∧ ∀z∈S,leadingFace A s.val.1.1 s.val.1.2 z→leadingFace B s.val.2.1 s.val.2.2 z→eval z f=0:=
    (pair_test_or_separator pr up A B _ _ _ _ s.property).resolve_left (fun h=>yes ⟨_,_,_,_,s.property,h⟩)
  choose F nf vanish using one
  let f:=∏s:K,F s
  have prime:=(coordPrime S pr)
  have good:f∉coordIdeal S:=by
    intro hf;obtain ⟨s,_,ss⟩:=prime.prod_mem_iff.mp hf
    obtain ⟨x,xs,nx⟩:=nf s;exact nx (ss x xs)
  refine ⟨f,?_,?_⟩
  · by_contra! no;exact good no
  · intro x hx;obtain ⟨xs,i,j,k,l,d,fa,fb⟩:=hx
    let s:K:=⟨((i,j),(k,l)),d⟩
    unfold f;rw [map_prod];exact Finset.prod_eq_zero (Finset.mem_univ s) (vanish s x xs fa fb)
end EAC.ResultI.Weighted15.Fan
end
