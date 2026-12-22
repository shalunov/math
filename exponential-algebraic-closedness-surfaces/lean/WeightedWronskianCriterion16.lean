module
public import WeightedWronskianRealization16
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

variable {F E:Type} [Field F] [Field E] [Algebra F E]
theorem wronskian_nonsingular (D:Derivation F E E)
    (constants:∀z:E,D z=0→∃a:F,z=algebraMap F E a):
    ∀{N:ℕ}(z:Fin N→E),LinearIndependent F z→det (ordinaryWronskian D z)≠0:=by
  classical
  intro N
  induction N with
  | zero=>intro z _;simp
  | succ n ih=>
    intro z independent van
    let tail:=fun i:Fin n=>z i.succ
    have hind:LinearIndependent F tail:=independent.comp _ (Fin.succ_injective _)
    have winj:Function.Injective (ordinaryWronskian D tail).vecMul:=vecMul_injective_iff_isUnit.mpr
      ((ordinaryWronskian D tail).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (ih tail hind)))
    have cut (a:Fin (n+1)→E)(a0:a 0=0)
        (ha:∀r:Fin n,∑i,a i*D^[r.val] (z i)=0):a=0:=by
      have tailzero:(fun i:Fin n=>a i.succ)=0:=by
        apply winj;change (fun i=>a i.succ) ᵥ* ordinaryWronskian D tail=0 ᵥ* _;rw [Matrix.zero_vecMul];funext r
        have h:=ha r;rw [Fin.sum_univ_succ,a0,zero_mul,zero_add] at h
        exact h
      funext i;cases i using Fin.cases with
      | zero=>exact a0
      | succ i=>exact congrFun tailzero i
    obtain ⟨b,bnz,hb⟩:=Matrix.exists_vecMul_eq_zero_iff.mpr van
    have bz(r:Fin (n+1)):∑i,b i*D^[r.val] (z i)=0:=congrFun hb r
    have nb:b 0≠0:=fun h=>bnz (cut b h (fun r=>bz r.castSucc))
    let a:=fun i=>(b 0)⁻¹*b i
    have one:a 0=1:=inv_mul_cancel₀ nb
    have eq(r:Fin (n+1)):∑i,a i*D^[r.val] (z i)=0:=by
      simp only [a,mul_assoc,←Finset.mul_sum,bz,mul_zero]
    have da:(fun i=>D (a i))=0:=by
      apply cut _ (one ▸ D.map_one_eq_zero)
      intro r
      have e:=congrArg D (eq r.castSucc)
      simp only [map_sum,Derivation.leibniz,Fin.castSucc_mk,smul_eq_mul,Finset.sum_add_distrib,map_zero] at e
      have ed:∑i,a i*D (D^[r.val] (z i))=0:=by simpa only [Fin.val_succ,Function.iterate_succ_apply'] using eq r.succ
      have h':(∑i,a i*D (D^[r.val] (z i)))+∑i,D^[r.val] (z i)*D (a i)=0:=e
      rw [ed,zero_add] at h';simpa only [mul_comm] using h'
    choose c hc using (fun i=>constants (a i) (congrFun da i))
    have cz:∑i,c i • z i=0:=by
      have h:=eq 0;simp only [Fin.val_zero,Function.iterate_zero,Function.id_def] at h
      simp_rw [Algebra.smul_def,←hc];exact h
    have zero:=Fintype.linearIndependent_iff.mp independent c cz 0
    exact one_ne_zero ((one.symm.trans (hc 0)).trans ((congrArg (algebraMap F E) zero).trans (map_zero _)))
end EAC.ResultI.Weighted15.Wronskian16
end
