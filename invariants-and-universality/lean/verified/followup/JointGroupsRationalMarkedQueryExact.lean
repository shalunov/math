module
public import JointGroupsRationalMarkedProductExact
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
open scoped Cardinal Classical
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

section Host
variable {I : Type v} [DecidableEq I] {X : I → Type u} [∀ i, AddCommGroup (X i)]
variable {Y : Type u} [AddCommGroup Y] (F : MultilinearMap ℤ X Y)
variable (v : ∀ i, X i) {i j : I}

theorem multilinear_update_nsmul (m : ℕ) (k : I) (x : X k) :
    F (Function.update v k (m • x)) = m • F (Function.update v k x) := by
  simpa only [natCast_zsmul] using F.map_update_smul v k (m:ℤ) x

theorem multilinear_equal_roots_two_ports (hne : i ≠ j) (m : ℕ) {x x' : X i}
    (h : m • x = m • x') (y : X j) (hy : m • y = v j) :
    F (Function.update v i x) = F (Function.update v i x') := by
  let u := Function.update v j y
  have e (z : X i) :
      F (Function.update v i z) = m • F (Function.update u i z) := by
    let w := Function.update u i z
    have hkeep : w j = y := by simp only [w,u,Function.update_of_ne (Ne.symm hne),Function.update_self]
    have hret : Function.update w j y = w := by
      rw [← hkeep,Function.update_eq_self]
    have eq := multilinear_update_nsmul F w m j y
    rw [hret] at eq
    have hv : Function.update w j (m • y) = Function.update v i z := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Function.update_self,hy,Function.update_of_ne (Ne.symm hne)]
      · simp only [w,u,Function.update_of_ne hk]
        by_cases hki : k = i
        · subst k
          simp only [Function.update_self]
        · simp only [Function.update_of_ne hki,Function.update_of_ne hk]
    exact hv ▸ eq
  rw [e x,e x',← multilinear_update_nsmul F u m i x,← multilinear_update_nsmul F u m i x',h]
end Host

theorem rational_reciprocal_root (j : ℕ) :
    (primeEnumeration j).val • primeReciprocal j = (1 : ℚ) := by
  rw [nsmul_eq_mul,primeReciprocal,mul_inv_cancel₀]
  exact_mod_cast (primeEnumeration j).property.ne_zero

end
end IU.Root.Ch17.JointGroups
