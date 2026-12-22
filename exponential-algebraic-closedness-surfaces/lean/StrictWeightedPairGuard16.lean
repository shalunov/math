module
public import WeightedContactRotation16
public import WeightedPersistentFaces15
public import StrictImaginaryUniqueness15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ} {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def realFace (A:I→Vec n→L[ℂ]ℂ)(i j:I)(x:Vec n):Prop:=(A i x).re=(A j x).re ∧ ∀s,(A s x).re≤(A i x).re
def truePair (A:I→Vec n→L[ℂ]ℂ)(B:J→Vec n→L[ℂ]ℂ)(s:Pairs I J)(x:Vec n):Vec 2:=
  ![(A s.1.1-A s.1.2) x,(B s.2.1-B s.2.2) x]

def persists (S:Set (Vec n))(A:I→Vec n→L[ℂ]ℂ)(B:J→Vec n→L[ℂ]ℂ)(s:Pairs I J)(x:Vec n)(u:Fin 2→ℝ):Prop:=
  ∀g:(Fin 2→ℝ)→Vec n,ContinuousAt g u→g u=x→
    (∀ᶠv in 𝓝 u,g v∈S ∧truePair A B s (g v)=imagCenter v)→
    ∀ᶠv in 𝓝 u,realFace A s.1.1 s.1.2 (g v) ∧ realFace B s.2.1 s.2.2 (g v)

theorem universal_face_guard {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ)(B:J→Vec n→L[ℂ]ℂ)(s:Pairs I J)(dom:Dominant S (truePair A B s)):
    ∃H:BP n,H∉coordIdeal S ∧∀x,eval x H≠0→
      realFace A s.1.1 s.1.2 x→ realFace B s.2.1 s.2.2 x→∀u,truePair A B s x=imagCenter u→persists S A B s x u:=by
  let E:=edgePolys A B s.1.1 s.1.2 s.2.1 s.2.2
  let P (j:Fin 2):BP n:=C (-Complex.I)*E j
  let π (x:Vec n)(i:Fin 2):=eval x (P i)
  have val (x:Vec n):π x=(-Complex.I) • truePair A B s x:=by
    funext i;fin_cases i <;>simp [π,P,E,edgePolys,truePair,smul_eq_mul]
  have d:Dominant S π:=by
    intro h ph zero z
    have pol:Poly (fun y:Vec 2=>h ((-Complex.I) • y)):=ph.comp _ (fun i=>Poly.mul (.c _) (.x i))
    have t:=dom _ pol (fun x xs=>by simpa only [←val] using zero x xs) (Complex.I • z)
    simpa [smul_smul,neg_mul] using t
  let rot {T:Type} (G:T→Vec n→L[ℂ]ℂ)(i:T):Vec n→L[ℂ]ℂ:=Complex.I • G i
  have rf {T:Type} [Fintype T] [Nonempty T] (G:T→Vec n→L[ℂ]ℂ)(i j:T)(x:Vec n):leadingFace (rot G) i j x↔realFace G i j x:=by
    simp [rot,leadingFace,realFace,smul_eq_mul,Complex.mul_im]
  obtain ⟨D,dn,da⟩:=persistent_faces S pr up P d (rot A)
  obtain ⟨F,fn,fb⟩:=persistent_faces S pr up P d (rot B)
  let H:BP n:=aeval P (D*F)
  have ev (x:Vec n):eval x H=eval (π x) (D*F):=comp_aeval_apply P (aeval x) (D*F)
  refine ⟨H,?_,?_⟩
  · intro hz
    exact mul_ne_zero dn fn (MvPolynomial.funext (fun v=>(d _ (poly_eval _) (fun x xs=>(ev x).symm.trans (hz x xs)) v).trans (map_zero _).symm))
  intro x live fa ff u center g ct gu frame
  have pval {v:Fin 2→ℝ} {y:Vec n} (eq:truePair A B s y=imagCenter v):π y=realBase v:=by
    rw [val,eq];funext j
    change (-Complex.I)*(Complex.I*(v j:ℂ))=(v j:ℂ)
    rw [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  have nz:eval (realBase u) D*eval (realBase u) F≠0:=by simpa only [ev,pval center,map_mul] using live
  have fr:∀ᶠv in 𝓝 u,g v∈S ∧π (g v)=realBase v:=frame.mono (fun v hv=>⟨hv.1,pval hv.2⟩)
  have a:=da u (left_ne_zero_of_mul nz) g ct fr _ _ ((rf ..).mpr (gu ▸ fa))
  have b:=fb u (right_ne_zero_of_mul nz) g ct fr _ _ ((rf ..).mpr (gu ▸ ff))
  exact (a.and b).mono fun v hh=>⟨(rf ..).mp hh.1,(rf ..).mp hh.2⟩
end EAC.ResultI.Weighted15.Fan
end
