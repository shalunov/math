module
public import WeightedFixedSheet15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem fixed_pair_separator {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (Q:Fin 2→BP n) (dq:Dominant S (fun x r=>eval x (Q r)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    (dom:Dominant S (fun x=>![(A i-A j) x,(B k-B l) x])) (zero:¬ActiveProjection S Q A B):
    ∃f:BP n,(∃z∈S,eval z f≠0) ∧ ∀z∈S,leadingFace A i j z→leadingFace B k l z→eval z f=0:=by
  let P:=edgePolys A B i j k l
  let π (x:Vec n):=fun s=>eval x (P s)
  let ρ (x:Vec n):=fun s=>eval x (Q s)
  have same:π=(fun x=>![(A i-A j) x,(B k-B l) x]):=by funext x s;fin_cases s <;>simp [π,P,edgePolys]
  have hd:Dominant S π:=same ▸ dom
  obtain ⟨D,dn,branch⟩:=generic_contact_sheet S pr up A B i j k l dom
  obtain ⟨G,gn,_,atlas⟩:=prescribed_projection_atlas S pr up Q dq
  let f:=aeval P D*aeval Q G
  have fd (z:Vec n):eval z (aeval P D)=eval (π z) D:=comp_aeval_apply P (aeval z) D
  have fg (z:Vec n):eval z (aeval Q G)=eval (ρ z) G:=comp_aeval_apply Q (aeval z) G
  have nd:aeval P D∉coordIdeal S:=fun h=>dn (MvPolynomial.funext fun v=>(hd _ (poly_eval D) (fun x xs=>(fd x).symm.trans (h x xs)) v).trans (map_zero _).symm)
  have ng:aeval Q G∉coordIdeal S:=fun h=>gn (MvPolynomial.funext fun v=>(dq _ (poly_eval G) (fun x xs=>(fg x).symm.trans (h x xs)) v).trans (map_zero _).symm)
  have nf:f∉coordIdeal S:=fun h=>((coordPrime S pr).mem_or_mem h).elim nd ng
  refine ⟨f,?_,?_⟩
  · by_contra! no;exact nf no
  intro x xs fa fb;by_contra hh
  have nz:eval (π x) D*eval (ρ x) G≠0:=by simpa only [f,map_mul,fd,fg] using hh
  let u:Fin 2→ℝ:=fun r=>(π x r).re
  obtain ⟨g,eq,ag,inside,ge⟩:=branch x xs fa fb (left_ne_zero_of_mul nz)
  change g (realBase u)=x at eq
  obtain ⟨F⟩:=atlas (ρ x) (right_ne_zero_of_mul nz)
  have frame:Nonempty (FiberFrame S ρ (ρ (g (realBase u)))):=by rw [eq];exact ⟨F⟩
  exact zero (fixed_base_detects_sheet pr up A B i j k l u g ag inside (ge.mono fun _ h=>h.1) (ge.mono fun _ h=>h.2) Q dq (Classical.choice frame))

/-- The actual absence of a positive test for the SINGLE specified base
already produces a proper algebraic separating polynomial. It is not
assumed that zero currents calculated in different projections agree. -/
theorem fixed_separator {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (Q:Fin 2→BP n) (dq:Dominant S (fun x r=>eval x (Q r)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (zero:¬ActiveProjection S Q A B):
    ∃f:BP n,(∃x∈S,eval x f≠0) ∧ ∀x∈goodContacts S A B,eval x f=0:=by
  let K:Type _:={s:(I×I)×(J×J)//Dominant S (fun x=>![(A s.1.1-A s.1.2) x,(B s.2.1-B s.2.2) x])}
  choose F nf vanish using fun s:K=>fixed_pair_separator pr up Q dq A B s.val.1.1 s.val.1.2 s.val.2.1 s.val.2.2 s.property zero
  let f:=∏s:K,F s
  have prime:=coordPrime S pr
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
