module
public import StrictReachedRecords15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Return14
variable {q n m N:ℕ}
def circleVal (z:UnitAddCircle):ℂ:=AddCircle.toCircle z
def scale (θ:Tor n):Vec n:=fun i=>circleVal (θ i)
theorem circleVal_nz (z:UnitAddCircle):circleVal z≠0:=Circle.coe_ne_zero _
theorem circleVal_sum {J:Type*} (s:Finset J) (f:J→UnitAddCircle):
    circleVal (∑j∈s,f j)=∏j∈s,circleVal (f j):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [circleVal]
  | insert j s hj ih=>rw [Finset.sum_insert hj,Finset.prod_insert hj,←ih];exact congrArg ((↑) : Circle→ℂ) (AddCircle.toCircle_add _ _)
theorem weight_circle (w:HExp q N m) (θ:Tor N) (i:Fin m):
    (∏b:Fin q × Fin N,scale θ b.2 ^ w i b)=circleVal (torEval θ (exponentRow w i)):=by
  change _=circleVal (∑j,exponentRow w i j • θ j)
  rw [circleVal_sum,Fintype.prod_prod_type_right]
  apply Finset.prod_congr rfl;intro j _
  simp only [exponentRow,circleVal,AddCircle.toCircle_zsmul,Circle.coe_pow,zpow_natCast,scale,Finset.prod_pow_eq_pow_sum]
theorem torEval_sub_left (θ φ:Tor n) (r:Row n):torEval (θ-φ) r=torEval θ r-torEval φ r:=by
  simp [torEval,zsmul_sub,Finset.sum_sub_distrib]
theorem fixed_record (w:HExp q N m) (s:Vec m) (θ φ:Tor N) (k:Fin m)
    (rows:∀i,s i≠0→torEval θ (exponentRow w i-exponentRow w k)=torEval φ (exponentRow w i-exponentRow w k)) :
    ∃a:ℂ,a≠0 ∧ scaledRecord w s (scale (θ-φ))=a • s := by
  refine ⟨_,circleVal_nz (torEval (θ-φ) (exponentRow w k)),?_⟩
  funext i;rw [scaledRecord,weight_circle];change _=_ * s i
  by_cases dead:s i=0
  · simp [dead]
  have one:=rows i dead
  have eq:=sub_eq_zero.mpr one
  rw [←torEval_sub_left,map_sub,sub_eq_zero] at eq
  rw [eq,mul_comm]
theorem support_scale_iff (w:HExp q N m) (s:Vec m) (D:Vec N) (live:∀i,D i≠0)
    (a:ℂ) (na:a≠0) (fixed:scaledRecord w s D=a • s) (y:Vec N):
    diagV D y∈HSupport w s ↔ y∈HSupport w s := by
  have tests (H:HBlocks q N):HEval w s (scaledRows D H)=0 ↔ HEval w s H=0:=by
    rw [←scaled_heval,fixed,heval_multiple,mul_eq_zero];simp [na]
  constructor
  · intro old H th
    let G:HBlocks q N:=fun l j=>H l j/D j
    have eq:scaledRows D G=H:=by funext l j;exact div_mul_cancel₀ _ (live j)
    exact eq ▸ (tests G).mpr (old G ((scaled_through D G y).mp (eq.symm ▸ th)))
  · intro old H th
    exact (tests H).mp (old (scaledRows D H) ((scaled_through D H y).mpr th))
end EAC.ResultI.Phase15
end
