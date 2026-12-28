import IU1077PrimitiveCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {H K : Subgroup G} {x v : G}

theorem shifted_power (hx : x ∈ normalizer K) (hv : v ∈ K) (i p : ℕ) :
    ∃ u ∈ K, (v*x^i)^p = x^(p*i)*u := by
  induction p with
  | zero => exact ⟨1,one_mem _,by simp⟩
  | succ p ih =>
    obtain ⟨u,hu,e⟩ := ih
    refine ⟨(x^i)⁻¹*(u*v)*x^i,
      (mem_normalizer_iff''.mp (pow_mem hx i) _).mp (mul_mem hu hv),?_⟩
    rw [pow_succ,e,Nat.succ_mul,pow_add]
    group

theorem power_residue (le : K ≤ H) (hx : x ∈ normalizer K) (hv : v ∈ K)
    {i p m : ℕ} (hm : x^m ∈ H) (e : p*i%m = 1) : ((v*x^i)^p)⁻¹*x ∈ H := by
  obtain ⟨u,hu,w⟩ := shifted_power hx hv i p
  have a : p*i = 1 + m*(p*i/m) := by
    have := Nat.mod_add_div (p*i) m
    rw [e] at this
    exact this.symm
  have l : ∃ r : ℕ, p*i = 1 + m*r := ⟨_,a⟩
  obtain ⟨r,b⟩ := l
  rw [w,b,pow_add,pow_one,pow_mul,mul_inv_rev,mul_inv_rev,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
  exact mul_mem (inv_mem (le hu)) (inv_mem (pow_mem hm r))

end
end IU1077.Cap.Filling
