module
public import WeightedWronskianWidth16
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

variable {F E:Type} [Field F] [Field E] [Algebra F K] [Algebra F E] [Algebra K E]
variable (δ:Derivation F K K)(D:Derivation F E E)
def jet (r γ:K):ℕ→K
  | 0=>γ
  | n+1=>δ (jet r γ n)+r*jet r γ n

theorem factored_jet (compat:∀z:K,D (algebraMap K E z)=algebraMap K E (δ z))
    (r γ:K)(t:E)(ht:D t=algebraMap K E r*t)(s:ℕ):
    D^[s] (algebraMap K E γ*t)=algebraMap K E (jet δ r γ s)*t:=by
  induction s with
  | zero=>rfl
  | succ s ih=>rw [Function.iterate_succ_apply',ih,Derivation.leibniz,compat,ht];simp only [jet,map_add,map_mul,smul_eq_mul];ring

def ordinaryWronskian {N:ℕ}(z:Fin N→E):Matrix (Fin N) (Fin N) E:=fun i r=>D^[r.val] (z i)
theorem iterate_sum_const (c:J→K)(hc:∀j,D (algebraMap K E (c j))=0)(v:J→E)(s:ℕ):
    D^[s] (∑j,algebraMap K E (c j)*v j)=∑j,algebraMap K E (c j)*D^[s] (v j):=by
  induction s with
  | zero=>rfl
  | succ s ih=>
    rw [Function.iterate_succ_apply',ih,map_sum]
    apply sum_congr rfl;intro j _
    rw [Derivation.leibniz,hc,smul_zero,add_zero,smul_eq_mul,Function.iterate_succ_apply']

theorem formal_wronskian {N:ℕ}(compat:∀z:K,D (algebraMap K E z)=algebraMap K E (δ z))
    (φ:L K b→ₐ[K]E)(α:J→Fin b→ℤ)(r γ:J→K)(c:Fin N→J→K)
    (cc:∀i j,δ (c i j)=0)
    (logarithm:∀j,D (φ (single (α j) 1))=algebraMap K E (r j)*φ (single (α j) 1)):
    let t:=fun j=>φ (single (α j) 1);let z:=fun i=>∑j,algebraMap K E (c i j)*(algebraMap K E (γ j)*t j)
    let H:=fun j (s:Fin N)=>jet δ (r j) (γ j) s.val
    φ (shiftedDet α c H)=φ (single (-total α) 1)*det (ordinaryWronskian D z):=by
  intro t z H
  have eval1 (a:Fin b→ℤ)(u:K):φ (single a u)=algebraMap K E u*φ (single a 1):=by
    rw [←φ.commutes u,←map_mul];congr 1
    change single a u=AddMonoidAlgebra.single 0 u*AddMonoidAlgebra.single a 1
    rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
  have mat:φ.toRingHom.mapMatrix (bankMatrix α c H)=ordinaryWronskian D z:=by
    ext i s
    change φ ((∑j,(single (α j) (c i j):L K b) • (fun r=>algebraMap K (L K b) (H j r))) s)=D^[s.val] (z i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change φ (∑j,((single (α j) (c i j):L K b) * algebraMap K (L K b) (H j s)))=D^[s.val] (z i)
    rw [map_sum,show D^[s.val] (z i)=_ from iterate_sum_const D (c i)
      (fun j=>by rw [compat,cc,map_zero]) (fun j=>algebraMap K E (γ j)*t j) s.val]
    apply sum_congr rfl;intro j _
    rw [map_mul,φ.commutes,eval1,factored_jet δ D compat _ _ _ (logarithm j)];dsimp [t,H];ring
  unfold shiftedDet;rw [map_mul,show φ (det (bankMatrix α c H))=_ from RingHom.map_det φ.toRingHom _,mat]

theorem monomial_unit {E:Type} [Field E] [Algebra K E] (φ:L K b→ₐ[K]E)(α:Fin b→ℤ):
    φ (single α 1)≠0:=by
  have eq:φ (single α 1)*φ (single (-α) 1)=1:=by rw [←map_mul,AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul];exact map_one _
  exact left_ne_zero_of_mul_eq_one eq
end EAC.ResultI.Weighted15.Wronskian16
end
