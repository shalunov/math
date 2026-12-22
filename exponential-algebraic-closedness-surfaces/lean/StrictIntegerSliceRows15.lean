module
public import StrictMaxFreeCoordinates15
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {n k r : ℕ} {K : Type} [Field K] [CharZero K]

def pivotRows (b : Fin r ↪ Fin n) (c : Fin k ↪ Fin n) (a : Fin k → ℤ) (v : Fin k → Fin r → ℤ) :
    Rows k n := fun i j => (if j=c i then a i else 0) + ∑ l, if j=b l then v i l else 0

theorem pivotRows_value (b : Fin r ↪ Fin n) (c : Fin k ↪ Fin n) (a : Fin k → ℤ) (v : Fin k → Fin r → ℤ)
    (x : Fin n → K) (i : Fin k) :
    (∑ j,((pivotRows b c a v i j : ℤ):K)*x j) = (a i:K)*x (c i) + ∑ l,(v i l:K)*x (b l) := by
  classical
  simp only [pivotRows,Int.cast_add,Int.cast_sum,apply_ite (Int.cast (R:=K)),Int.cast_zero,add_mul,
    Finset.sum_add_distrib,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (j:Fin n) (l:Fin r)=>
    if j=b l then (v i l:K)*x j else 0)]
  simp

theorem pivotRows_independent (b : Fin r ↪ Fin n) (c : Fin k ↪ Fin n) (a : Fin k → ℤ) (v : Fin k → Fin r → ℤ)
    (disj : ∀ i l,c i≠b l) (ha : ∀ i,a i ≠ 0) : Indep (pivotRows b c a v) := by
  intro y
  let z (j : Fin n) : ℂ := ∑ i, if c i=j then y i/(a i:ℂ) else 0
  have bz (l) : z (b l) = 0 := by simp [z,disj]
  have cz (i) : z (c i) = y i/(a i:ℂ) := by simp [z,c.injective.eq_iff]
  refine ⟨z,funext fun i=>?_⟩
  change (∑ j,((pivotRows b c a v i j:ℤ):ℂ)*z j) = y i
  rw [pivotRows_value,cz]
  have nz : (a i:ℂ) ≠ 0 := by exact_mod_cast ha i
  simp only [bz,mul_zero,Finset.sum_const_zero,add_zero]
  field_simp

/-- Full codimension row reduction for any nonconstant derivative tuple.
The rows are integral, solve every complex right-hand side and annihilate
the tuple; the remaining coordinate subtuple is integer-independent. -/
theorem independent_rows_and_coordinates (g : Fin n → K) (nonzero : g≠0) :
    ∃ k, k<n ∧ ∃ A : Rows k n, Indep A ∧ (∀ i,∑ j,(A i j:K)*g j=0) ∧
      ∃ b : Fin (n-k) ↪ Fin n, LinearIndependent ℤ (g ∘ b) := by
  classical
  obtain ⟨r,pos,le,b,li,dep⟩ := maximal_free_coordinates g nonzero
  let J := (range b)ᶜ
  have hj : Fintype.card J = n-r := by
    rw [show Fintype.card J = Fintype.card (Fin n)-Fintype.card (range b) from Fintype.card_compl_set (range b),Fintype.card_range b,Fintype.card_fin,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hj).symm
  let c : Fin (n-r) ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have out (i) : c i ∉ range b := (e i).property
  have disj (i l) : c i ≠ b l := fun eq => out i ⟨l,eq.symm⟩
  choose a ha v hv using fun i=>dependence_pivot (g ∘ b) li (g (c i)) (dep (c i) (out i))
  refine ⟨n-r,by omega,pivotRows b c a v,pivotRows_independent b c a v disj ha,
    fun i=>(pivotRows_value b c a v g i).trans (hv i),?_⟩
  rw [show n-(n-r)=r by omega]
  exact ⟨b,li⟩

end EAC.ResultI.StrictCone
end
