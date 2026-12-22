module
public import WeightedTrueTwoFans16
public import StrictVertical14
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
open Normal14
variable {n d:ℕ} {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def rotateSpace (n:ℕ):Vec n ≃L[ℂ]Vec n:=coordEquiv (fun _=>Complex.I) (fun _=>Complex.I_ne_zero)
theorem rotate_apply (x:Vec n):rotateSpace n x=Complex.I • x:=rfl
def rotated (S:Set (Vec n)):Set (Vec n):=rotateSpace n '' S
theorem rotate_prime {S:Set (Vec n)}(pr:ClosedPrime S):ClosedPrime (rotated S):=
  StrictCone.prime_linear_image pr (rotateSpace n).toLinearEquiv
theorem rotated_dom_iff {S:Set (Vec n)}(F:Vec n→Vec d)(eq:∀x,F (rotateSpace n x)=rotateSpace d (F x)):
    Dominant (rotated S) F↔Dominant S F:=by
  constructor
  · intro h f hf vanish u
    let G:=fun z:Vec d=>f ((rotateSpace d).symm z)
    have pol:Poly G:=hf.comp _ (fun i=>StrictCone.poly_linear ((LinearMap.proj i).comp (rotateSpace d).symm.toLinearMap))
    have g:=h G pol (by rintro _ ⟨x,xs,rfl⟩;simp only [eq,G,ContinuousLinearEquiv.symm_apply_apply];exact vanish x xs) (rotateSpace d u)
    simpa [G] using g
  · intro h f hf vanish u
    let G:=fun z:Vec d=>f (rotateSpace d z)
    have pol:Poly G:=hf.comp _ (fun i=>StrictCone.poly_linear ((LinearMap.proj i).comp (rotateSpace d).toLinearMap))
    have g:=h G pol (fun x xs=>by dsimp only [G];rw [←eq];exact vanish _ ⟨x,xs,rfl⟩) ((rotateSpace d).symm u)
    simpa [G] using g
theorem rotate_dimension {S:Set (Vec n)}:AtLeast (rotated S) id d↔AtLeast S id d:=by
  constructor <;>rintro ⟨r,h⟩
  · exact ⟨r,(rotated_dom_iff (fun x:Vec n=>fun i=>x (r i)) (fun _=>rfl)).mp h⟩
  · exact ⟨r,(rotated_dom_iff (fun x:Vec n=>fun i=>x (r i)) (fun _=>rfl)).mpr h⟩
theorem rotate_weighted {S:Set (Vec n)}(w:Fin n→ℕ)(act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S):
    ∀x∈rotated S,∀t:ℂ,t≠0→weightScale w t x∈rotated S:=by
  rintro _ ⟨x,xs,rfl⟩ t nt
  refine ⟨_,act x xs t nt,?_⟩
  funext i;change Complex.I*(t^(w i)*x i)=t^(w i)*(Complex.I*x i);ring
theorem rotate_pair {S:Set (Vec n)}(L M:Vec n→L[ℂ]ℂ):
    Dominant (rotated S) (fun x=>![L x,M x]) ↔ Dominant S (fun x=>![L x,M x]):=by
  apply rotated_dom_iff
  intro x;rw [rotate_apply x,rotate_apply (n:=2)]
  funext i;fin_cases i <;>simp
theorem rotate_face (A:I→Vec n→L[ℂ]ℂ)(i j:I)(x:Vec n):
    leadingFace A i j (rotateSpace n x)↔(A i x).re=(A j x).re ∧ ∀s,(A s x).re≤(A i x).re:=by
  simp [leadingFace,rotate_apply,Complex.mul_im,smul_eq_mul]
def goodReal (S:Set (Vec n))(A:I→Vec n→L[ℂ]ℂ)(B:J→Vec n→L[ℂ]ℂ):Set (Vec n):=
  {x|x∈S ∧ ∃i j k l,Dominant S (fun z=>![(A i-A j) z,(B k-B l) z]) ∧
       ((A i x).re=(A j x).re ∧ ∀s,(A s x).re≤(A i x).re) ∧
       ((B k x).re=(B l x).re ∧ ∀s,(B s x).re≤(B k x).re)}
theorem rotated_good {S:Set (Vec n)}(A:I→Vec n→L[ℂ]ℂ)(B:J→Vec n→L[ℂ]ℂ)(x:Vec n):
    rotateSpace n x∈goodContacts (rotated S) A B↔x∈goodReal S A B:=by
  simp only [goodContacts,goodReal,mem_setOf_eq,rotate_face,rotate_pair]
  have same:rotateSpace n x∈rotated S ↔ x∈S:= (rotateSpace n).injective.mem_set_image
  rw [same]
end EAC.ResultI.Weighted15.Fan
end
