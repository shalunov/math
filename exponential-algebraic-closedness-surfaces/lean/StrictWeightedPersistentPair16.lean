module
public import StrictWeightedPairGuard16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ} {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem persistent_real_pair {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ)(B:J→Vec n→L[ℂ]ℂ)
    (dense:∀f:BP n,(∃x∈S,eval x f≠0)→∃x∈goodReal S A B,eval x f≠0)
    (G:Pairs I J→BP n)(gn:∀s,Dominant S (truePair A B s)→G s∉coordIdeal S):
    ∃s:Pairs I J,Dominant S (truePair A B s) ∧ ∃x∈S,eval x (G s)≠0 ∧
      realFace A s.1.1 s.1.2 x ∧ realFace B s.2.1 s.2.2 x ∧
      ∃u,truePair A B s x=imagCenter u ∧persists S A B s x u:=by
  let K:Type _:={s:Pairs I J //Dominant S (truePair A B s)}
  choose H hn stable using fun s:K=>universal_face_guard pr up A B s.val s.property
  let F:=∏s:K,H s*G s.val
  have prime:=coordPrime S pr
  have nf:F∉coordIdeal S:=by
    intro c;obtain ⟨s,_,v⟩:=prime.prod_mem_iff.mp c
    exact (prime.mem_or_mem v).elim (hn s) (gn _ s.property)
  obtain ⟨x,⟨xs,i,j,k,l,dom,af,bf⟩,ex⟩:=dense F (by by_contra! h;exact nf h)
  let s:K:=⟨((i,j),(k,l)),dom⟩
  have h:eval x (H s)*eval x (G s.val)≠0:=by
    have each:=Finset.prod_ne_zero_iff.mp (show ∏s:K,eval x (H s*G s.val)≠0 by simpa only [F,map_prod] using ex) s (Finset.mem_univ _)
    simpa only [map_mul] using each
  let u:Fin 2→ℝ:=fun o=>(truePair A B s.val x o).im
  have eu:truePair A B s.val x=imagCenter u:=by
    funext o;apply Complex.ext
    · fin_cases o <;>simp [truePair,s,imagCenter,imagScalar,Complex.mul_re,ContinuousLinearMap.sub_apply,af.1,bf.1]
    · simp only [u,imagCenter,imagScalar,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.ofReal_re]
  exact ⟨s.val,dom,x,xs,right_ne_zero_of_mul h,af,bf,u,eu,stable s x (left_ne_zero_of_mul h) af bf u eu⟩
end EAC.ResultI.Weighted15.Fan
end
