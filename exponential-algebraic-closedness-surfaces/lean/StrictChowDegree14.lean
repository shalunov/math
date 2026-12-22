module
public import StrictPureChow14
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {σ J : Type} [Fintype J]

/-- A finite constructible description imposes a true uniform degree ceiling on a nonzero
principal vanishing ideal. No bound on a hidden eliminant or on its component count is assumed. -/
theorem constructible_degree (t : J→ℕ) (D : ℕ) (f : J→MvPolynomial σ ℂ)
    (g : (j:J)→Fin (t j)→MvPolynomial σ ℂ) (deg : ∀j i,(g j i).totalDegree≤D)
    (X : Set (σ→ℂ)) (form : ∀x,x∈X ↔ ∃j,eval x (f j)≠0 ∧ ∀i,eval x (g j i)=0)
    (F : MvPolynomial σ ℂ) (nz : F≠0) (principal : ∀P,(∀x∈X,eval x P=0) ↔ F∣P) :
    F.totalDegree≤Fintype.card J*D := by
  have vanish := (principal F).mpr dvd_rfl
  have one (j:J) : ∃h : MvPolynomial σ ℂ,h≠0 ∧ h.totalDegree≤D ∧
      ∀x:σ→ℂ,eval x (f j)≠0→(∀i,eval x (g j i)=0)→eval x h=0 := by
    by_cases active : ∃x : σ→ℂ,eval x (f j)≠0 ∧ ∀i,eval x (g j i)=0
    · obtain ⟨x,live,hit⟩:=active
      have some : ∃i,g j i≠0 := by
        by_contra! all
        have eq : F*f j=0 := by
          apply MvPolynomial.funext
          intro z
          rw [map_mul,map_zero]
          by_cases e : eval z (f j)=0
          · rw [e,mul_zero]
          · rw [vanish z ((form z).mpr ⟨j,e,fun i=>by rw [all i,map_zero]⟩),zero_mul]
        have fj := (mul_eq_zero.mp eq).resolve_left nz
        exact live (by rw [fj,map_zero])
      obtain ⟨i,hi⟩:=some
      exact ⟨g j i,hi,deg _ _,fun x _ h=>h i⟩
    · exact ⟨1,one_ne_zero,by simp,fun x a b=>(active ⟨x,a,b⟩).elim⟩
  choose h hn hd hv using one
  let G:=∏j,h j
  have ng : G≠0 := Finset.prod_ne_zero_iff.mpr fun j _=>hn j
  have div : F∣G := (principal G).mp (by
    intro x hx
    obtain ⟨j,nj,hit⟩:=(form x).mp hx
    simp only [G,map_prod,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and]
    exact ⟨j,hv j x nj hit⟩)
  calc
    F.totalDegree ≤ G.totalDegree := totalDegree_le_of_dvd_of_isDomain div ng
    _ ≤ ∑j,(h j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑_j:J,D := Finset.sum_le_sum fun j _=>hd j
    _ = _ := by simp
end EAC.ResultI.Return14
end
