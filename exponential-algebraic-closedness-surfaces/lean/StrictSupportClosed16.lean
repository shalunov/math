module
public import StrictFrozenFan16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone
variable {n q m:ℕ}
theorem centered_test_poly (V:HExp q (n+1) m) (c:Vec m) (A:Fin q × Fin n→ℂ):
    Poly (fun z:Vec n=>HEval V c (centeredPlanes z A)):=by
  classical
  have hp (j:Fin q) (k:Fin (n+1)):Poly (fun z:Vec n=>centeredPlanes z A j k):=by
    cases k using Fin.cases with
    | zero => exact (Poly.finsum Finset.univ (fun i z=>A (j,i)*z i) (fun i=>(Poly.c _).mul (Poly.x i))).neg
    | succ k => exact Poly.c _
  exact Poly.finsum Finset.univ _ (fun i=>(Poly.c _).mul
    (Poly.finprod Finset.univ _ (fun j=>(hp j.1 j.2).pow (V i j))))
theorem centered_recovers {z:Vec n} {H:HBlocks q (n+1)} (hz:Through H (Fin.cons 1 z)):
    centeredPlanes z (fun j=>H j.1 j.2.succ)=H:=by
  funext l k;cases k using Fin.cases with
  | zero =>
    have e:=hz l;change (∑i,H l i * (Fin.cons (α:=fun _=>ℂ) 1 z i))=0 at e
    rw [Fin.sum_univ_succ] at e;simp only [Fin.cons_zero,Fin.cons_succ,mul_one] at e
    change -(∑i,H l i.succ*z i)=H l 0;linear_combination -e
  | succ i=>rfl

/-- The toric portion of EVERY projective incidence support is relatively
algebraically closed. Neither validity, purity nor irreducibility is needed. -/
theorem toric_support_closed (V:HExp q (n+1) m) (c:Vec m):ClosedG (toricSupport V c):=by
  refine ⟨fun p hp=>hp.2.1,?_⟩
  intro p tp alg
  refine ⟨?_,tp,?_⟩
  · funext i;exact alg (fun z=>z (Sum.inl i)) (Poly.x (Sum.inl i : Coord n)) (fun y hy=>congrFun hy.1 i)
  · intro H thr
    let a : Fin q × Fin n→ℂ:=fun j=>H j.1 j.2.succ
    have test:=alg _ ((centered_test_poly V c a).comp (fun z i=>z (.inr i)) (fun i=>Poly.x _)) (fun y hy=>by
      apply hy.2.2 _;intro l;rw [centered_eq];simp [direction,coords])
    change HEval V c (centeredPlanes p.2 a)=0 at test
    rwa [centered_recovers thr] at test
end EAC.ResultI.Phase15
end
