module
public import StrictChowIdentify14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {d n : ℕ}
/-- Fixed linear encoding: no coefficient is chosen after the parameter. -/
theorem chow_linear_encoding (D:ℕ) : ∃m,∃v:HExp (d+1) (n+1) m,
    ∃e:Fin m≃BoxSlot (AllPlanes d n) D,∃sgn:Vec m,
      ∀c:BoxSlot (AllPlanes d n) D→ℂ,∀H,HEval v (fun j=>c (e j)*sgn j) H=eval (toCoeff H) (pack c) := by
  let S:=BoxSlot (AllPlanes d n) D
  let e:=(Fintype.equivFin S).symm
  let sign (s:S):=∏j,scalarSign j^s.val j
  refine ⟨_,fun i b=>(e i).val (planeIndex.symm b),e,fun i=>sign (e i),fun c H=>?_⟩
  have each (i:Fin (Fintype.card S)) :
      (c (e i)*sign (e i))*(∏b:Fin (d+1)×Fin (n+1), H b.1 b.2 ^ (e i).val (planeIndex.symm b)) =
      c (e i)*∏j,toCoeff H j^(e i).val j := by
    unfold sign
    simp_rw [coeff_sign,mul_pow]
    rw [Finset.prod_mul_distrib,mul_assoc]
    congr 2
    simpa using planeIndex.symm.prod_comp (fun j : AllPlanes d n=>H (planeIndex j).1 (planeIndex j).2 ^ (e i).val j)
  unfold HEval
  simp_rw [each]
  rw [e.sum_comp (fun s:S=>c s * ∏j,toCoeff H j^s.val j)]
  simpa only [AlgHom.id_apply,observedMonomial] using (observed_eval c (toCoeff H) (AlgHom.id ℂ ℂ)).symm
end EAC.ResultI.Return14
end
