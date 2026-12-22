module
public import StrictDenseMultisection16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
namespace EAC.ResultI.Phase15
open Return14
variable {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
variable {n m q:ℕ}
abbrev FamilyPolynomial (R:Type) [CommSemiring R] (n:ℕ):=MvPolynomial (Fin n⊕Fin n) R
def universalPlane (A:Fin q×Fin n→ℂ)(l:Fin q)(j:Fin (n+1)):FamilyPolynomial R n:=
  Fin.cases (-(∑i,C (algebraMap ℂ R (A (l,i)))*X (.inl i))) (fun i=>C (algebraMap ℂ R (A (l,i)))) j
def faceTest (V:HExp q (n+1) m) (c:Fin m→R) (A:Fin q×Fin n→ℂ):FamilyPolynomial R n:=
  ∑i,C (c i)*∏j,universalPlane A j.1 j.2 ^ V i j
def unitTest (i:Fin n):FamilyPolynomial R n:=X (.inl i)*X (.inr i)-1
def faceEquations (V:HExp q (n+1) m) (c:Fin m→R):Set (FamilyPolynomial R n):=
  range (faceTest V c) ∪ range unitTest

theorem evaluate_face (V:HExp q (n+1) m) (c:Fin m→R) (τ:R→ₐ[ℂ]ℂ) (y:Fin n⊕Fin n→ℂ) (A):
    eval₂ τ.toRingHom y (faceTest V c A)=HEval V (fun i=>τ (c i)) (centeredPlanes (fun i=>y (.inl i)) A):=by
  have plane(l:Fin q)(j:Fin (n+1)):eval₂ τ.toRingHom y (universalPlane A l j)=centeredPlanes (fun i=>y (.inl i)) A l j:=by
    cases j using Fin.cases with
    | zero=>simp [universalPlane,centeredPlanes,MvPolynomial.eval₂_sum,τ.commutes]
    | succ i=>simp [universalPlane,centeredPlanes,τ.commutes]
  change eval₂Hom _ _ _=_
  simp only [faceTest,map_sum,map_mul,map_prod,map_pow,eval₂Hom_C,HEval]
  apply Finset.sum_congr rfl;intro i _
  congr 1;apply Finset.prod_congr rfl;intro j _;rw [show (eval₂Hom τ.toRingHom y) (universalPlane A j.1 j.2)=_ from plane j.1 j.2]

theorem toric_equations (V:HExp q (n+1) m) (c:Fin m→R) (τ:R→ₐ[ℂ]ℂ) (y:Fin n⊕Fin n→ℂ):
    (∀P∈faceEquations V c,eval₂ τ.toRingHom y P=0) ↔
     (∀i,y (.inl i)*y (.inr i)=1)∧Fin.cons 1 (fun i=>y (.inl i))∈HSupport V (fun i=>τ (c i)):=by
  constructor
  · intro vanish
    have u(i):=vanish (unitTest i) (Or.inr (mem_range_self i))
    refine ⟨fun i=>by simpa [unitTest,sub_eq_zero] using u i,?_⟩
    intro H pass
    let A:Fin q×Fin n→ℂ:=fun j=>H j.1 j.2.succ
    rw [←centered_recovers pass,←evaluate_face];exact vanish (faceTest V c A) (Or.inl (mem_range_self A))
  · rintro ⟨u,inc⟩ P (⟨A,rfl⟩|⟨i,rfl⟩)
    · rw [evaluate_face];apply inc;intro l
      change (∑ j,centeredPlanes _ A l j * (Fin.cons (α:=fun _:Fin (n+1)=>ℂ) 1 (fun i=>y (.inl i))) j)=0
      simp [centeredPlanes,Fin.sum_univ_succ]
    · simp [unitTest,u]

theorem chow_face_multisection (V:HExp q (n+1) m) (c:Fin m→R)
    (dense:∀r:R,r≠0→∃τ:R→ₐ[ℂ]ℂ,τ r≠0∧(toricSupport V (fun i=>τ (c i))).Nonempty):
    ∃P:Fin n→Polynomial R,(∀i,P i≠0)∧∃h:R,h≠0∧∀τ:R→ₐ[ℂ]ℂ,τ h≠0→
       ∃y:Vec n,(0,y)∈toricSupport V (fun i=>τ (c i))∧∀i,(P i).eval₂ τ.toRingHom (y i)=0:=by
  have lifted(r:R)(nr:r≠0):∃τ:R→ₐ[ℂ]ℂ,∃y:Fin n⊕Fin n→ℂ,τ r≠0∧∀P∈faceEquations V c,eval₂ τ.toRingHom y P=0:=by
    obtain ⟨τ,nt,p,hp⟩:=dense r nr
    refine ⟨τ,Sum.elim p.2 (fun i=>(p.2 i)⁻¹),nt,(toric_equations ..).mpr ⟨fun i=>mul_inv_cancel₀ (hp.2.1 i),hp.2.2⟩⟩
  obtain ⟨P,nz,h,hn,sel⟩:=dense_multisection (faceEquations V c) lifted
  refine ⟨fun i=>P (.inl i),fun i=>nz _,h,hn,fun τ live=>?_⟩
  obtain ⟨y,pass,root⟩:=sel τ live
  obtain ⟨u,mem⟩:=(toric_equations V c τ y).mp pass
  refine ⟨fun i=>y (.inl i),⟨rfl,fun i=>?_,mem⟩,fun i=>root _⟩
  exact left_ne_zero_of_mul ((u i).trans_ne one_ne_zero)
end EAC.ResultI.Phase15
end
