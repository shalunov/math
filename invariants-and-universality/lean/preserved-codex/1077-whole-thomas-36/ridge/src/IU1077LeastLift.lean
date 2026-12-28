import IU1077PeriodCapture
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] (W : Alphabet G) (f : G →* D)

theorem least_conjugate (hf : Surjective f) (x : D) :
    ∃ z : G, IsConj (f z) x ∧ ∀ u : G, ∀ r ∈ f.ker,
      W.d 1 z ≤ W.d (r*u) (z*u) := by
  have ex : ∃ n, ∃ z, IsConj (f z) x ∧ W.d 1 z = n := by
    obtain ⟨z,rfl⟩ := hf x
    exact ⟨_,z,IsConj.refl _,rfl⟩
  obtain ⟨z,hz,e⟩ := Nat.find_spec ex
  refine ⟨z,hz,?_⟩
  intro u r hr
  have eq : IsConj (f z) (f ((r*u)⁻¹*(z*u))) := by
    apply isConj_iff.mpr
    refine ⟨(f u)⁻¹,?_⟩
    rw [map_mul,map_inv,map_mul,map_mul,MonoidHom.mem_ker.mp hr,one_mul,inv_inv,mul_assoc]
  have t := Nat.find_min' ex ⟨_,eq.symm.trans hz,rfl⟩
  rw [e]
  simpa only [← W.d_left (r*u) 1 ((r*u)⁻¹*(z*u)),mul_one,mul_inv_cancel_left] using t

theorem order_transfer {u v : D} (h : IsConj u v) (n : ℕ) (e : v^n = 1) : u^n = 1 := by
  obtain ⟨b,rfl⟩ := isConj_iff.mp h
  apply (MulAut.conj b).injective
  rw [map_pow,map_one]
  exact e

end
end IU1077.Alphabet
