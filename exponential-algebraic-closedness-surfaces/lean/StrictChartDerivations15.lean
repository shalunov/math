module
public import StrictExpIndependence15
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone.Freeze15
open Count.HP.Path
variable {K E:Type} [Field K] [Field E] [CharZero K] [Algebra ℂ K] [Algebra ℂ E]
  [Algebra K E] [IsScalarTower ℂ K E] {d:ℕ}

/-- Every rational vector field on a separable parameter chart acts on its
function field by the indicated linear combination of chart partials. No
assumption that individual ambient partials preserve the smaller field. -/
theorem lift_derivations (q:Fin d→K) (span:∀x:K,x∈(geom K).closure (range q))
    (δ:Fin d→Derivation ℂ E E)
    (coords:∀i j,δ i (algebraMap K E (q j))=if i=j then 1 else 0)
    (D:Derivation ℂ K K) :
    ∃Δ:Derivation ℂ E E, (∀x,Δ (algebraMap K E x)=algebraMap K E (D x)) ∧
      ∀x,Δ x=∑i,algebraMap K E (D (q i))*δ i x := by
  classical
  let Δ:Derivation ℂ E E:=∑i,(algebraMap K E (D (q i))) • δ i
  have dx (x:E):Δ x=∑i,algebraMap K E (D (q i))*δ i x:=by
    simp [Δ,Algebra.smul_def]
  let L:Derivation ℂ K E:=Δ.compAlgebraMap K-(Algebra.linearMap K E).compDer D
  have test (x:K):L x=Δ (algebraMap K E x)-algebraMap K E (D x):=rfl
  refine ⟨Δ,fun x=>sub_eq_zero.mp ((test x).symm.trans (Forms.kill_algebraic L _ ?_ (span x))),dx⟩
  rintro _ ⟨j,rfl⟩
  simp [test,dx,coords]

/-- The shortest-relation theorem applied to actual chartwise chain
rules on a finite separable coordinate projection. -/
theorem sheet_linear_independence {J:Type} [Fintype J] (q:Fin d→K)
    (span:∀x:K,x∈(geom K).closure (range q)) (δ:Fin d→Derivation ℂ E E)
    (coords:∀i j,δ i (algebraMap K E (q j))=if i=j then 1 else 0)
    (z:J→K) (y:J→E) (nz:∀j,y j≠0) (sep:∀i j,i≠j→Transcendental ℂ (z j-z i))
    (chain:∀i j,δ i (y j)=y j*δ i (algebraMap K E (z j))) : LinearIndependent K y := by
  apply exponential_linear_independence z y nz sep
  intro c eq D
  obtain ⟨Δ,restrict,apply'⟩:=lift_derivations q span δ coords D
  have log (j:J):Δ (y j)=y j*algebraMap K E (D (z j)):=by
    rw [←restrict,apply',apply',Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by rw [chain];ring
  have rel:=congrArg Δ eq
  simp only [map_sum,map_zero,Algebra.smul_def,Derivation.leibniz,smul_eq_mul,restrict,log] at rel
  convert rel using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def,map_add,map_mul];simp only [Algebra.algebraMap_self_apply];ring

end EAC.ResultI.StrictCone.Freeze15
end
