module
public import RelativeSupportLattice14
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {K : Type} [Field K] [Algebra ℂ K] {n k m r t : ℕ}
    {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

def combined (A : Rows k n) (H : Rows r n) : Rows (k+r) n :=
  (Sum.elim A H) ∘ finSumFinEquiv.symm

theorem combined_left (A : Rows k n) (H : Rows r n) (i : Fin k) :
    combined A H (finSumFinEquiv (.inl i)) = A i := by simp [combined,Sum.elim]
theorem combined_right (A : Rows k n) (H : Rows r n) (i : Fin r) :
    combined A H (finSumFinEquiv (.inr i)) = H i := by simp [combined,Sum.elim]

theorem combined_indep (A : Rows k n) (B : Rows n k) (C : Rows m n) (D : Rows n m)
    (hAB : A*B=1) (hAD : A*D=0) (hCB : C*B=0) (hCD : C*D=1)
    (U : Rows r m) (hu : LinearIndependent ℤ U.row) : Indep (combined A (U*C)) := by
  let J : Matrix (Fin r) (Fin m) ℂ := fun i j => algebraMap ℤ ℂ (U i j)
  have hi : LinearIndependent ℤ (fun i j => U i j) := hu
  have hUI : LinearIndependent ℂ (fun i => algebraMap ℤ ℂ ∘ (fun j => U i j)) :=
    (linearIndependent_algebraMap_comp_iff (v := fun i j => U i j) (R := ℤ) (S := ℂ)).mpr hi
  have hUI' : LinearIndependent ℂ J.row := hUI
  have hU : Indep U := (LinearIndependent.mulVec_surjective (M := J) hUI')
  have add {a b : ℕ} (M : Rows a b) (x y : Vec b) : addMap M (x+y) = addMap M x + addMap M y := by
    funext i; simp [addMap,lin,mul_add,Finset.sum_add_distrib]
  have zero {a b : ℕ} (x : Vec b) : addMap (0 : Rows a b) x = 0 := by funext i; simp [addMap,lin]
  intro y
  let v : Vec k := fun i => y (finSumFinEquiv (.inl i))
  let w : Vec r := fun i => y (finSumFinEquiv (.inr i))
  obtain ⟨z,hz⟩ := hU w
  let x := addMap B v + addMap D z
  have hA : addMap A x = v := by rw [show x = _ from rfl,add,← add_comp,← add_comp,hAB,hAD,EAC.add_one,zero,add_zero]
  have hC : addMap C x = z := by rw [show x = _ from rfl,add,← add_comp,← add_comp,hCB,hCD,EAC.add_one,zero,zero_add]
  refine ⟨x,funext (fun i => ?_)⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    change lin (combined A (U*C) _) x = _
    rw [combined_left]; exact congrFun hA i
  | inr i =>
    change lin (combined A (U*C) _) x = _
    rw [combined_right]
    exact congrFun ((add_comp U C x).trans ((congrArg (addMap U) hC).trans hz)) i

theorem projected_lifts (hq : Generic V q) (hc : ClosedG V) (A : Rows k n)
    (C : Rows m n) (U : Rows r m) :
    let W := combined A (U*C)
    let ψ := (relativeEval hq hc A C).comp (coset U.vecMulLinear.toAddMonoidHom 1)
    ∀ i : Coord (k+r), ∃ x : LaurentRing (slowField q A) r, (ψ x : K) = q (fun p => block W p i) := by
  classical
  let W := combined A (U*C)
  let ψ := (relativeEval hq hc A C).comp (coset U.vecMulLinear.toAddMonoidHom 1)
  change ∀ i : Coord (k+r), ∃ x : LaurentRing (slowField q A) r, (ψ x : K) = q (fun p => block W p i)
  intro i
  cases i with
  | inl i =>
    let c : slowField q A := ∑ j, (W i j : slowField q A) * slowValue q A (.inl j)
    refine ⟨algebraMap _ _ c,?_⟩
    change (ψ (algebraMap _ _ c) : K) = _
    rw [ψ.commutes]
    have eq : (fun p : Point n => block W p (.inl i)) =
        ∑ j, algebraMap ℂ (Point n → ℂ) (W i j) * (fun p => p.1 j) := by
      funext p; rw [Finset.sum_apply]; rfl
    rw [eq]
    change (totalField q).val ((slowField q A).val c) = _
    simp only [c,map_sum,map_mul,map_intCast]
    rfl
  | inr i =>
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j =>
      refine ⟨algebraMap _ _ (slowValue q A (.inr j)),?_⟩
      change (ψ (algebraMap _ _ _) : K) = q (fun p => chi (combined A (U*C) _) p.2)
      rw [ψ.commutes,combined_left]
      exact genericMon_val hq hc (A j)
    | inr j =>
      refine ⟨single (standardUnit j) 1,?_⟩
      change (ψ (single (standardUnit j) 1) : K) = q (fun p => chi (combined A (U*C) _) p.2)
      rw [combined_right,← genericMon_val hq hc]
      apply congrArg Subtype.val
      change relativeEval hq hc A C (coset U.vecMulLinear.toAddMonoidHom 1 (single (standardUnit j) 1)) = _
      rw [coset_single]
      have e : U.vecMulLinear.toAddMonoidHom (standardUnit j) = U j := Matrix.single_one_vecMul j U
      simp only [MonoidHom.one_apply,Units.val_one,mul_one,e,relativeEval,lift_single,one_smul]
      exact (genericMon_comp hq hc C U j).symm

/-- Any proper enlargement of the tight rows that is rank deficient on V
    contradicts the original maximality, even before saturating its lattice. -/
theorem maximal_excludes (hV : Surface V) (A : Rows k n) (mx : Maximal V A)
    (W : Rows t n) (hk : k<t) (ht : t<n) (ind : Indep W) : ProjectDim V W (t+1) := by
  by_contra h
  obtain ⟨S,hs,U,b,hb,he⟩ := saturate_rows ind
  have satI : Indep S := by
    obtain ⟨D,hD⟩ := hs
    exact fun x => ⟨addMap D x,by rw [← add_comp,hD,EAC.add_one]⟩
  apply mx.2 t hk S
  refine ⟨by omega,ht,satI,hs,fun hS => ?_⟩
  apply with_generic hV.1.2.1
  intro K _ _ _ q hq
  have hl := rank_low (F := block S) hV.1.1 hq (fun i => clear_pair S (Poly.x i)) hS
  exact h (rank_high hq (hl.trans (((geom K).cRk_mono (block_span hV.1.1 hq W S U b hb he)).trans
    ((geom K).cRk_closure _).le)))

/-- Full affine support of the actual generic relative equation follows from
    maximality of the original tight rows (manuscript Lemma pre, second claim).
    All proper Newton ranks and the rank-one endpoint are included. -/
theorem original_full_support (hq : Generic V q) (hV : Surface V) (A : Rows k n) (mx : Maximal V A)
    (B : Rows n k) (C : Rows m n) (D : Rows n m) (dims : k+m=n) (split : B*A+D*C=1)
    (lo : AtLeast V (EAC.joint A) (k+1)) (hi : ¬AtLeast V (EAC.joint A) (k+2))
    (F : LaurentRing (slowField q A) m) (hF : Irreducible F) (hz : relativeEval hq hV.1.1 A C F = 0) :
    FullQ (supportDirections F) := by
  classical
  by_contra hn
  obtain ⟨r,pos,lt,U,a,ind,supp⟩ := smaller_row_space F hF hn
  obtain ⟨e1,e2,e3,e4⟩ := complement_blocks A B C D dims split
  let W := combined A (U*C)
  have hh := maximal_excludes hV A mx W (by omega) (by omega) (combined_indep A B C D e1 e2 e3 e4 U ind)
  obtain ⟨s,hs⟩ := hh
  have alg : AlgebraicIndependent ℂ (fun i => q (fun p => block W p (s i))) :=
    indep_of_dominant hs fun _ hf => q_project hV.1.1 hq W
      (hf.comp (fun z i => z (s i)) (fun _ => Poly.x _))
  choose x he using projected_lifts hq hV.1.1 A C U
  let ψ := (relativeEval hq hV.1.1 A C).comp (coset U.vecMulLinear.toAddMonoidHom 1)
  have ind' : AlgebraicIndependent ℂ (ψ.restrictScalars ℂ ∘ (x ∘ s)) := by
    apply AlgebraicIndependent.of_comp (totalField q).val
    change AlgebraicIndependent ℂ (fun i => (ψ (x (s i)) : K))
    have eq : (fun i => (ψ (x (s i)) : K)) = (fun i => q (fun p => block W p (s i))) := funext fun i => he (s i)
    rwa [eq]
  have := projected_rank_drop _ F hF.ne_zero hz a _ supp (slowField_degree hq hV.1.1 A lo hi) _ ind'
  omega

end EAC.ResultI.Count.HP.Path.Relative
end
