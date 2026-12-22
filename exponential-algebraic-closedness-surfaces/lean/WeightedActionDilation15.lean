module
public import WeightedTransportCoefficient15
public import WeightedWallDilation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e r:ℕ} {S T:Set (Vec n)} {π ρ:Vec n→Vec e}

theorem cycleCoeff_const_mul (S:Set (Vec n)) (π:Vec n→Vec e) (p q:Fin e→Normal14.BP n)
    (c:ℂ) (f:Vec n→ℂ):cycleCoeff S π p q (fun x=>c*f x)=c*cycleCoeff S π p q f:=by
  unfold cycleCoeff;rw [←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro u
  by_cases h:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos h,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;unfold coeffForm;ring
  · simp [frameTrace,h]

theorem cycleCoeff_eigen (X:Vec n≃L[ℂ]Vec n) (U:Vec e≃L[ℂ]Vec e)
    (mem:∀x,X x∈T↔x∈S) (sq:∀x∈S,ρ (X x)=U (π x)) (p q:Fin e→Normal14.BP n) (ψ:Vec n→ℂ)
    (a b:Fin e→ℂ) (hp:∀i x,eval (X x) (p i)=a i*eval x (p i)) (hq:∀i x,eval (X x) (q i)=b i*eval x (q i)):
    cycleCoeff T ρ p q ψ=((∏i,a i)*conj (∏i,b i))*cycleCoeff S π p q (ψ∘X):=by
  simpa only [coordDil_det] using cycleCoeff_covariance X U (coordDil a) (coordDil b) mem sq p p q q ψ
    (fun x=>funext fun i=>hp i x) (fun x=>funext fun i=>hq i x)

theorem doubleBank_eigen (s:Fin n→ℝ) (p:Fin r→Normal14.BP n) (a:Fin r→ℂ)
    (hp:∀i x,eval (coordDil (fun k=>(s k:ℂ)) x) (p i)=a i*eval x (p i)) (i k:Fin n):
    ∀j x,eval (coordDil (fun k=>(s k:ℂ)) x) (doubleBank i k p j)=
      ((Fin.cons (s i:ℂ) (Fin.cons (s k:ℂ) a):Fin ((r+1)+1)→ℂ) j)*eval x (doubleBank i k p j):=by
  intro j x;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) j
  · simp [doubleBank,coordDil_apply]
  · simp [doubleBank,coordDil_apply]
  · simpa [doubleBank] using hp l x

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem wall_action_dilation {S T:Set (Vec n)} {π ρ:Vec n→Vec ((r+1)+1)} (s:Fin n→ℝ) (nz:∀i,(s i:ℂ)≠0)
    (U:Vec ((r+1)+1)≃L[ℂ]Vec ((r+1)+1))
    (mem:∀x,coordDil (fun k=>(s k:ℂ)) x∈T↔x∈S) (sq:∀x∈S,ρ (coordDil (fun k=>(s k:ℂ)) x)=U (π x))
    (p q:Fin r→Normal14.BP n) (c d:Fin r→ℂ)
    (hp:∀i x,eval (coordDil (fun k=>(s k:ℂ)) x) (p i)=c i*eval x (p i))
    (hq:∀i x,eval (coordDil (fun k=>(s k:ℂ)) x) (q i)=d i*eval x (q i))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a b:ℝ) (ap:0<a) (bp:0<b)
    (hA:∀i x,A i (coordDil (fun k=>(s k:ℂ)) x)=(a:ℂ)*A i x) (hB:∀i x,B i (coordDil (fun k=>(s k:ℂ)) x)=(b:ℂ)*B i x)
    (ε δ:ℝ) (ep:0<ε) (dp:0<δ) (f:Vec n→ℂ):
    leviAction T ρ p q f (wall A (a*ε)) (wall B (b*δ))=
      ((a:ℂ)*b*(∏i,c i)*conj (∏i,d i))*leviAction S π p q (fun x=>f (coordDil (fun k=>(s k:ℂ)) x)) (wall A ε) (wall B δ):=by
  let X:=coordEquiv (fun k=>(s k:ℂ)) nz
  unfold leviAction;simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>?_
  let P:=doubleBank i k p
  let Q:=doubleBank j l q
  let h:=fun x:Vec n=>leviCoeff i j (wall A (a*ε)) x*f x*leviCoeff k l (wall B (b*δ)) x
  change cycleCoeff T ρ P Q h=_
  rw [cycleCoeff_eigen X U mem sq P Q h _ _ (doubleBank_eigen s p c hp i k) (doubleBank_eigen s q d hq j l)]
  simp only [Fin.prod_cons,map_mul,Complex.conj_ofReal]
  rw [←cycleCoeff_const_mul,←cycleCoeff_const_mul]
  apply congrArg (cycleCoeff S π P Q);funext y
  have ea:=wall_coeff_scale A s a ap hA ep y i j
  have eb:=wall_coeff_scale B s b bp hB dp y k l
  let x:=coordDil (fun k=>(s k:ℂ)) y
  change _*_*leviCoeff i j (wall A (a*ε)) x=_ at ea
  change _*_*leviCoeff k l (wall B (b*δ)) x=_ at eb
  change _*(leviCoeff i j (wall A (a*ε)) x*f x*leviCoeff k l (wall B (b*δ)) x)=_*(leviCoeff i j (wall A ε) y*f x*leviCoeff k l (wall B δ) y)
  linear_combination (norm:=ring_nf) (∏i,c i)*conj (∏i,d i)*f x*(congrArg₂ (·*·) ea eb)
end Fan
end EAC.ResultI.Weighted15
end
