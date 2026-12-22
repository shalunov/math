module
public import StrictChowCoefficients14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {σ : Type} [Fintype σ] {n d : ℕ}

def expBox (σ : Type) [Fintype σ] (D : ℕ) : Finset (σ→₀ℕ) :=
 Finset.univ.image (fun u : σ→Fin (D+1)=>Finsupp.equivFunOnFinite.symm (fun i=>(u i).val))

theorem support_box (P : MvPolynomial σ ℂ) (D : ℕ) (h : P.totalDegree≤D) : P.support⊆expBox σ D := by
  intro s mem
  let u (i : σ) : Fin (D+1):=⟨s i,Nat.lt_succ_of_le (((monomial_le_degreeOf i mem).trans (degreeOf_le_totalDegree P i)).trans h)⟩
  apply Finset.mem_image.mpr
  exact ⟨u,Finset.mem_univ _,by ext; rfl⟩

theorem eval_box (P : MvPolynomial σ ℂ) (D : ℕ) (h : P.totalDegree≤D) (x : σ→ℂ) :
   eval x P=∑s∈expBox σ D,P.coeff s * ∏i,x i ^ s i := by
  rw [eval_eq']
  apply Finset.sum_subset (support_box P D h)
  intro s mem no
  simp [(MvPolynomial.notMem_support_iff.mp no)]

def planeIndex : AllPlanes d n ≃ Fin (d+1)×Fin (n+1) where
  toFun:=Sum.elim (fun z=>(z.1,z.2.succ)) (fun l=>(l,0))
  invFun:=fun z=>Fin.cases (Sum.inr z.1) (fun i=>Sum.inl (z.1,i)) z.2
  left_inv:=by rintro (⟨l,i⟩|l) <;> rfl
  right_inv:=by rintro ⟨l,i⟩; refine Fin.cases ?_ (fun j=>?_) i <;> rfl

def scalarSign : AllPlanes d n→ℂ := Sum.elim (fun _=>1) (fun _=>-1)

theorem coeff_sign (H : HBlocks (d+1) (n+1)) (i : AllPlanes d n) :
    toCoeff H i=scalarSign i * H (planeIndex i).1 (planeIndex i).2 := by
  rcases i with ⟨l,i⟩|l <;> simp [toCoeff,scalarSign,planeIndex]

/-- For a degree bound chosen BEFORE the base parameter, one common finite bank of exponents
works for every coefficient vector. The witnessed formula is exact on all hyperplane tuples. -/
theorem uniform_chow_encoding (D : ℕ) : ∃m,∃v : HExp (d+1) (n+1) m,
    ∀F : MvPolynomial (AllPlanes d n) ℂ,F.totalDegree≤D → ∃c : Vec m,
      ∀H : HBlocks (d+1) (n+1),HEval v c H=eval (toCoeff H) F := by
  let S:=expBox (AllPlanes d n) D
  let e:=(Fintype.equivFin S).symm
  refine ⟨_,fun i b=>(e i).val (planeIndex.symm b),fun F bd=>⟨fun i=>F.coeff (e i).val * ∏j,scalarSign j^(e i).val j,fun H=>?_⟩⟩
  rw [eval_box F D bd]
  let A (s : AllPlanes d n→₀ℕ):= F.coeff s * ∏j,toCoeff H j ^ s j
  have each (i : Fin (Fintype.card S)) :
      (F.coeff (e i).val * ∏j,scalarSign j^(e i).val j) *
      (∏b : Fin (d+1)×Fin (n+1),H b.1 b.2 ^ (e i).val (planeIndex.symm b)) = A (e i).val := by
    unfold A
    simp_rw [coeff_sign,mul_pow]
    rw [Finset.prod_mul_distrib,mul_assoc]
    congr 2
    simpa using planeIndex.symm.prod_comp (fun j : AllPlanes d n=>H (planeIndex j).1 (planeIndex j).2 ^ (e i).val j)
  unfold HEval
  simp_rw [each]
  rw [e.sum_comp (fun s=>A s.val)]
  exact Finset.sum_attach S A
end EAC.ResultI.Return14
end
