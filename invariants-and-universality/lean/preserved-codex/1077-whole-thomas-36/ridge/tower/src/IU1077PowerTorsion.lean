import IU1077MixedPrime
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
  (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

include h hg eq hh line

theorem eventual_torsion :
    ∃ N : ℕ, ∀ n, N < n → Nat.Prime n → Odd n → ∀ (M : Stage) (f : L.Q →* M.Q),
      Surjective f → f.ker = normalClosure ({w^n} : Set L.Q) → orderOf (f w) = n →
      PrimeTorsion M := by
  let W := metric L
  obtain ⟨B,b⟩ := W.bounded_torsion hh
  obtain ⟨N,t⟩ := eventually_new h hg eq hh line
  let m := 2*(100*(B+W.span w C δ+1)+100*W.span w C δ)*W.width δ
  refine ⟨N+m+depth W w C δ,?_⟩
  intro n hn pn on' M f hf he o y ny fy
  obtain ⟨z,c,old|new⟩ := lift_torsion h hg eq hh line f
    (show depth W w C δ < n by omega) hf he fy
  · obtain ⟨x,hx,fx,bx⟩ := b z old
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
      old_lift h hg eq hh line f he (show m < n by omega) hf fx bx ne⟩
  have ow : PrimeOrbit (f w) := ⟨by rw [o]; exact pn,by rw [o]; exact on',
    t n (by omega) f hf he o⟩
  apply PrimeOrbit.conjugate _ c
  apply ow.power
  · obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp new
    rw [map_zpow]
    exact zpow_mem (mem_zpowers _) _
  obtain ⟨u,rfl⟩ := isConj_iff.mp c
  exact fun e => ny (by rw [e,mul_one,mul_inv_cancel])

end
end IU1077.Cap.Filling
