module
public import WeightedFiltrationChoice16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

variable {F:Type} [Field F] [Algebra F K]
structure Expansion (F:Type) [Field F] [Algebra F K](v:J→K)(d:ℕ) where
  l:ℕ
  k:ℕ
  β:Fin l→K
  γ:Fin k→K
  C:Fin l→J→Fin k→F
  ind:LinearIndependent F β
  eqn:∀i j,β i*v j=∑t,algebraMap F K (C i j t)*γ t
  pl:0<l
  pk:0<k
  size:k*d^2≤l*(d^2+1)

theorem expand_bank (v:J→K){d:ℕ}(pd:0<d):Nonempty (Expansion F v d):=by
  classical
  obtain ⟨s,pl,pk,size⟩:=choose_coefficient_spans (F:=F) v pd
  let S:=coeffSpan F v s;let T:=coeffSpan F v (s+1)
  let B:=Module.finBasis F S;let G:=Module.finBasis F T
  let b:=fun i=>(B i).val;let g:=fun i=>(G i).val
  let w (i)(j:J):T:=⟨b i*v j,by rw [mul_comm];exact coeff_mul v s j (B i).property⟩
  let C:=fun i j t=>G.repr (w i j) t
  refine ⟨⟨_,_,b,g,C,?_,?_,pl,pk,size⟩⟩
  · exact B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · intro i j
    have h:=congrArg Subtype.val (G.sum_repr (w i j))
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Algebra.smul_def] using h.symm
end EAC.ResultI.Weighted15.Wronskian16
end
