import IU1077MixedConjugacy
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open Spin
variable {δ m B : ℕ} {t : L.Q} (A : Marking (metric L) δ m t)
    (hh : (metric L).FourPoint δ) (l : 50000*(B+1) ≤ m)
    {M : Stage} (f : L.Q →* M.Q) (hf : Surjective f)
    (he : f.ker = normalClosure ({t} : Set L.Q))
include h A hh l hf he
theorem inherits_normal {x : L.Q} (fin : IsOfFinOrder x)
    (b : ∀ v ∈ zpowers x, (metric L).d 1 v ≤ B) (ne : f x ≠ 1) :
    SelfNormal (f x) := by
  intro u hu
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hu
  let y := x^k
  have c : f y * u = u * f x := by
    unfold y
    rw [map_zpow,hk,MulAut.conj_apply,inv_mul_cancel_right]
  obtain ⟨z,mem,min⟩ := (metric L).least_coset f hf u 1
  have e : f z = u := by
    rw [map_one,zpowers_one_eq_bot,mem_bot,inv_mul_eq_one] at mem
    exact mem.symm
  have eqz := A.conjugator hh l f he (b x (mem_zpowers _))
    (b y (zpow_mem (mem_zpowers _) k)) mem min (by rw [e]; exact c) ne
  have nx : x ≠ 1 := fun d => ne (by rw [d,map_one])
  have m : z ∈ zpowers x := old_normalizer h nx fin z (by
    rw [MulAut.conj_apply,← eqz,mul_inv_cancel_right]
    exact zpow_mem (mem_zpowers _) _)
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp m
  rw [← e,map_zpow]
  exact zpow_mem (mem_zpowers _) _

theorem inherits_prime (b : ∀ z : L.Q, IsOfFinOrder z →
    ∃ x : L.Q, IsConj x z ∧ IsOfFinOrder x ∧ ∀ y ∈ zpowers x, (metric L).d 1 y ≤ B) :
    PrimeTorsion M := by
  intro y ny fy
  obtain ⟨z,c,old⟩ := A.torsion_lifts hh l f he hf ny fy
  obtain ⟨x,hx,fx,bx⟩ := b z old
  have cc : IsConj (f x) y := by
    obtain ⟨v,rfl⟩ := isConj_iff.mp hx
    apply IsConj.trans _ c
    rw [map_mul,map_inv,map_mul]
    exact isConj_iff.mpr ⟨_,rfl⟩
  have ne : f x ≠ 1 := by
    obtain ⟨u,rfl⟩ := isConj_iff.mp cc
    exact fun e => ny (by rw [e,mul_one,mul_inv_cancel])
  have nx : x ≠ 1 := fun e => ne (by rw [e,map_one])
  have p := old_prime h nx fx
  have : Fact (Nat.Prime (orderOf x)) := ⟨p⟩
  have or' : orderOf (f x) = orderOf x := orderOf_eq_prime
    (by rw [← map_pow,pow_orderOf_eq_one,map_one]) ne
  apply PrimeOrbit.conjugate _ cc
  exact ⟨by rw [or']; exact p,by rw [or']; exact (h.torsion x nx fx).1,
    inherits_normal h A hh l f hf he fx bx ne⟩

end
end IU1077.Cap.Filling
