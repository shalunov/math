module
public import OrdinaryWallOrbits16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
open Weighted15
variable {n:ℕ} {X:Set (Vec n)} {W:Set (Point n)} {A:Rows 2 n}
def realDiv (s:Option ℝ):WeightCone 2→ₗ[ℝ]ℝ:=match s with
  | none=>LinearMap.proj 0
  | some t=>LinearMap.proj 1 - t • LinearMap.proj 0

theorem realDiv_ne (s:Option ℝ):∃v:WeightCone 2,realDiv s v≠0:=by
  cases s with
  | none=>exact ⟨![1,0],one_ne_zero⟩
  | some t=>exact ⟨![0,1],by simp [realDiv]⟩
def coordL (A:Rows 2 n) (i:Fin 2):Vec n→ₗ[ℂ]ℂ:=(LinearMap.proj i).comp (integralRows A)
theorem coordL_eq (A:Rows 2 n) (i:Fin 2) (x:Vec n):coordL A i x=addMap A x i:=congrFun (integralRows_apply ..) _
theorem linear_orbits (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (F:Vec n→ₗ[ℂ]ℂ) (nn:∃x∈X,F x≠0):
    ∃T:Set (Vec n),T.Finite ∧ ∀x∈X,F x=0→x≠0→∃z∈T,∃c:ℂ,c≠0 ∧ x=c • z:=by
  let S:Set (Vec n):={x|x∈X ∧ F x=0}
  obtain ⟨P,eq⟩:=as_polynomial (poly_linear F)
  let w:Fin n→ℕ:=fun _=>1
  have ws (t:ℂ) (z:Vec n):weightScale w t z=t • z:=by ext j;simp [weightScale,w]
  obtain ⟨T,ft,_,orb⟩:=finite_weighted_exception hx dim (show S⊆X from fun _ h=>h.1) P
    (fun z hz=>(eq z).symm.trans hz.2) (by simpa only [←eq] using nn) w (fun _=>Nat.zero_lt_one)
    (fun z hz t tn=>by rw [ws];exact ⟨conic z hz.1 t tn,by rw [map_smul,hz.2,smul_zero]⟩)
  refine ⟨T,ft,fun x hx van nz=>?_⟩
  obtain ⟨z,h,c,nc,e⟩:=orb x ⟨hx,van⟩ nz
  exact ⟨z,h,c,nc,e.trans (ws ..)⟩

/-- Deficient ordinary quotient. Its real projection is contained in a
single real line, or all its purely imaginary fibres live in finitely
many complex orbits. The latter follows from a nonreal image line, not
from assuming that an arbitrary deficient parametrization is finite. -/
theorem deficient (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (A:Rows 2 n) (bad:¬Dominant X (addMap A)):
    (∃s:Option ℝ,∀x∈X,realDiv s (realVector (addMap A x))=0) ∨
    ∃T:Set (Vec n),T.Finite ∧ ∀x∈X,realVector (addMap A x)=0→x≠0→∃z∈T,∃c:ℂ,c≠0 ∧ x=c • z:=by
  let F:=coordL A 0
  let G:=coordL A 1
  by_cases nf:∃x∈X,F x≠0
  · by_cases ng:∃x∈X,G x≠0
    · have pair:WeightedPairImage X F G 1 1:=by
        intro x h c cn;exact ⟨c • x,conic x h c cn,by simp,by simp⟩
      have base:(fun z=>![F z,G z])=addMap A:=by funext z j;fin_cases j <;> exact coordL_eq .. 
      obtain ⟨s,_,rel⟩:=defective_pair_binomial hx (poly_linear F) (poly_linear G) (by decide : 0<1) pair (base ▸ bad) nf ng
      have e(x)(h:x∈X):addMap A x 1=s*addMap A x 0:=by simpa only [F,G,pow_one,coordL_eq] using rel x h
      by_cases re:s.im=0
      · left;refine ⟨some s.re,fun x h=>?_⟩
        change (addMap A x 1).re - s.re*(addMap A x 0).re=0
        rw [e x h,Complex.mul_re,re];ring
      right
      obtain ⟨T,ft,hit⟩:=linear_orbits hx dim conic F nf
      refine ⟨T,ft,fun x h real=>hit x h ?_⟩
      rw [show F x=addMap A x 0 from coordL_eq ..]
      have p:(addMap A x 0).re=0:=congrFun real 0
      have q:(addMap A x 1).re=0:=congrFun real 1
      rw [e x h,Complex.mul_re,p,mul_zero,zero_sub,neg_eq_zero] at q
      exact Complex.ext p ((mul_eq_zero.mp q).resolve_left re)
    · push_neg at ng
      left;refine ⟨some 0,fun x h=>?_⟩
      have z:addMap A x 1=0:=(coordL_eq A 1 x).symm.trans (ng x h)
      simp [realDiv,realVector,z]
  · push_neg at nf
    left;refine ⟨none,fun x h=>?_⟩
    have z:addMap A x 0=0:=(coordL_eq A 0 x).symm.trans (nf x h)
    simp [realDiv,realVector,z]
end EAC.ResultI.StrictCone.Ordinary16
end
