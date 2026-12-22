module
public import StrictIncidenceWitness14
@[expose] public section
noncomputable section
open Set Topology MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {q n d : ℕ}

def inHyperplaneVars (F : MvPolynomial (AllPlanes d n) ℂ) : MvPolynomial (Fin (d+1) × Fin (n+1)) ℂ :=
  aeval (Sum.elim (fun z=>X (z.1,z.2.succ)) (fun l=> -X (l,(0:Fin (n+1))))) F

theorem same_eval (F : MvPolynomial (AllPlanes d n) ℂ) (H : HBlocks (d+1) (n+1)) :
    eval (fun i : Fin (d+1)×Fin (n+1)=>H i.1 i.2) (inHyperplaneVars F)=eval (toCoeff H) F := by
  let z (i : Fin (d+1)×Fin (n+1)):=H i.1 i.2
  change (aeval z : MvPolynomial _ ℂ→ₐ[ℂ]ℂ) (aeval _ F)=aeval (toCoeff H) F
  rw [comp_aeval_apply]
  congr 1
  ext i
  rcases i with i|l <;> simp [toCoeff,z]

theorem chow_encoding {N : ℕ} (P : MvPolynomial (Fin q×Fin N) ℂ) :
    ∃m,∃v : HExp q N m,∃c : Vec m,∀H : HBlocks q N,
      HEval v c H=eval (fun i : Fin q×Fin N=>H i.1 i.2) P := by
  let e := (Fintype.equivFin P.support).symm
  refine ⟨_,fun i b=>(e i).val b,fun i=>P.coeff (e i).val,fun H=>?_⟩
  let A (s : (Fin q×Fin N)→₀ℕ) := P.coeff s * ∏i : Fin q×Fin N,H i.1 i.2 ^ s i
  change (∑i,A (e i).val)=_
  rw [e.sum_comp (fun i=>A i.val),eval_eq']
  exact Finset.sum_attach _ A
end EAC.ResultI.Return14
end
