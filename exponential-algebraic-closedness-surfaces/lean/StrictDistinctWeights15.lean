module
public import StrictMixedReturn15
@[expose] public section
noncomputable section
open Set MvPolynomial Filter Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {a q N m k:ℕ}
theorem distinct_weights (v:HExp q N m) :
    ∃k,∃w:HExp q N k,Function.Injective w ∧∃tag:Fin m→Fin k,∀i,w (tag i)=v i := by
  let S:=Finset.univ.image v
  let e:Fin (Fintype.card S)≃S:=(Fintype.equivFin S).symm
  let w:HExp q N (Fintype.card S):=fun i=>(e i).val
  refine ⟨_,w,Subtype.val_injective.comp e.injective,
    fun i=>e.symm ⟨v i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_⟩
  intro i;simp [w]

/-- A nonzero coefficient vector in a distinct-exponent bank defines a nonzero polynomial.
In particular no nonzero projective initial can disappear as a function of the hyperplanes. -/
theorem distinct_live {v:HExp q N m} (inj:Function.Injective v) {c:Vec m} (nz:c≠0) :
    ∃H,HEval v c H≠0 := by
  let s (i:Fin m):Fin q × Fin N →₀ℕ:=Finsupp.equivFunOnFinite.symm (v i)
  have sinj:Function.Injective s:=Finsupp.equivFunOnFinite.symm.injective.comp inj
  let P:MvPolynomial (Fin q × Fin N) ℂ:=∑i,monomial (s i) (c i)
  by_contra! vanish
  have zero:P=0:=by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    change (eval x) (∑i,monomial (s i) (c i))=0
    rw [map_sum]
    convert vanish (fun l j=>x (l,j)) using 1
    unfold HEval
    apply Finset.sum_congr rfl;intro i hi
    rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
    rfl
  apply nz;funext i
  have val:P.coeff (s i)=c i:=by
    change (∑j,monomial (s j) (c j)).coeff (s i)=c i
    rw [coeff_sum,Finset.sum_eq_single i]
    · simp
    · intro j _ ji;simp [coeff_monomial,sinj.ne ji]
    · simp
  rw [zero] at val;simpa using val.symm

def gather {R:Type*} [AddCommMonoid R] (tag:Fin m→Fin k) (c:Fin m→R) (j:Fin k):R :=
  ∑i,if tag i=j then c i else 0

theorem gather_heval (w:HExp q N k) (tag:Fin m→Fin k) (c:Vec m) (H:HBlocks q N) :
    HEval w (gather tag c) H=HEval (fun i=>w (tag i)) c H := by
  unfold HEval gather
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i hi
  rw [Finset.sum_eq_single (tag i)]
  · simp
  · intro j _ ne;simp [Ne.symm ne]
  · simp

theorem eval_gather {R:Type*} [CommRing R] [Algebra ℂ R] (τ:R→ₐ[ℂ]ℂ)
    (tag:Fin m→Fin k) (c:Fin m→R) (i:Fin k):τ (gather tag c i)=gather tag (fun j=>τ (c j)) i := by
  unfold gather;rw [map_sum]
  apply Finset.sum_congr rfl;intro j _;split <;> simp_all
end EAC.ResultI.Return14
end
