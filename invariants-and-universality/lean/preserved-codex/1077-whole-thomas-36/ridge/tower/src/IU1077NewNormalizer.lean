import IU1077PowerBands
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
theorem eventually_new :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ {D : Type} [Group D] (φ : L.Q →* D), Surjective φ →
      φ.ker = normalClosure ({w^n} : Set L.Q) → orderOf (φ w) = n → SelfNormal (φ w) := by
  let W := metric L
  obtain ⟨q,N,hq,cap⟩ := bands (W.d 1 w) (W.width δ) (W.span w C δ)
  refine ⟨N,?_⟩
  intro n hn D inst φ hf he o u m
  obtain ⟨i,j,a,b,d,li,lj,la,lb,t⟩ := short_residue hq (show 0 < n by omega) o m
  let x := w^i*(w^j)⁻¹
  let y := w^a*(w^b)⁻¹
  have e : φ y * u = u * φ x := by
    have k : MulAut.conj u (φ x) = φ y := by
      unfold x y
      rw [map_mul,map_inv,map_pow,map_pow,map_mul,map_inv,map_pow,map_pow,
        map_mul,map_inv,map_pow,map_pow]
      exact t
    exact (mul_inv_eq_iff_eq_mul.mp k).symm
  exact small_new_normalizer h hg eq hh line φ he (cap _ hn) hf
    (W.difference_bound _ (li.trans (Nat.le_add_left ..)) (lj.trans (Nat.le_add_left ..)))
    (W.difference_bound _ (la.trans (Nat.le_add_right ..)) (lb.trans (Nat.le_add_right ..)))
    (mul_mem (pow_mem (mem_zpowers _) _) (inv_mem (pow_mem (mem_zpowers _) _)))
    (mul_mem (pow_mem (mem_zpowers _) _) (inv_mem (pow_mem (mem_zpowers _) _)))
    (fun z => d (injective_pow_iff_not_isOfFinOrder.mpr (primitive_regular hg eq) (mul_inv_eq_one.mp z))) e

end
end IU1077.Cap.Filling
