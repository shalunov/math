module
public import Regular11
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
noncomputable section
open Set Polynomial Differential
namespace EAC.ResultI.Count.HP.Path.Residue.Line
variable {k F : Type} [Field k] [Field F] [Algebra k F] {t x : F}
  (h : Line k t)

theorem reg_scalar (t : F) (c : k) : algebraMap k F c ∈ reg k t := by
  simpa using reg_pol t (C c)

theorem reg_t (k : Type) [Field k] [Algebra k F] (t : F) : t ∈ reg k t := by
  simpa using reg_pol t (X : k[X])

def regular (k : Type) [Field k] [Algebra k F] (t : F) : Submodule k F where
  carrier := reg k t
  zero_mem' := (reg k t).zero_mem
  add_mem' := fun hx hy => (reg k t).add_mem hx hy
  smul_mem' := fun c _ hx => by
    rw [Algebra.smul_def]
    exact (reg k t).mul_mem (reg_scalar t c) hx

variable [Differential F] (d : Std k t)

def D (d : Std k t) : F →ₗ[k] F where
  toFun := deriv
  map_add' := map_add _
  map_smul' c x := by
    simp only [RingHom.id_apply,Algebra.smul_def,Derivation.leibniz,dc d,
      mul_zero,add_zero]
    rfl

include h d in
theorem lower [CharZero k] (m : ℕ) (hx : t^(m+1)*x ∈ reg k t)
    (hd : t * deriv x ∈ reg k t) : t^m*x ∈ reg k t := by
  have e := h.regD d hx
  have hp := (reg k t).mul_mem ((reg k t).pow_mem (reg_t k t) m) hd
  have hn : ((m+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hc := (reg k t).mul_mem (reg_scalar t (((m+1:ℕ):k)⁻¹)) ((reg k t).sub_mem e hp)
  have eq : algebraMap k F (((m+1:ℕ):k)⁻¹) *
      (deriv (t^(m+1)*x) - t^m*(t*deriv x)) = t^m*x := by
    rw [Derivation.leibniz,Derivation.leibniz_pow,dt d]
    simp only [Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,mul_one,map_inv₀,map_natCast]
    rw [show t^(m+1)*deriv x + x*((↑(m+1:ℕ) : F)*t^m) - t^m*(t*deriv x) =
      ((↑(m+1:ℕ):F)*(t^m*x)) by ring]
    exact inv_mul_cancel_left₀ (by simpa only [map_natCast] using (map_ne_zero (algebraMap k F)).mpr hn) _
  exact eq ▸ hc

include h d in
theorem exact_regular [CharZero k] (hd : t * deriv x ∈ reg k t) : x ∈ reg k t := by
  obtain ⟨n,hn⟩ := h.clear x
  induction n with
  | zero => simpa using hn
  | succ m ih => exact ih (h.lower d m hn hd)

include h d in
theorem pole_separate [CharZero k] :
    t⁻¹ ∉ LinearMap.range (D d) ⊔ regular k t := by
  intro hmem
  obtain ⟨u,⟨x,rfl⟩,g,hg,e⟩ := Submodule.mem_sup.mp hmem
  change deriv x + g = t⁻¹ at e
  have hr : t * deriv x ∈ reg k t := by
    rw [eq_sub_of_add_eq e,mul_sub,mul_inv_cancel₀ h.nz]
    exact (reg k t).sub_mem (reg k t).one_mem ((reg k t).mul_mem (reg_t k t) hg)
  apply h.simple_pole
  rw [← e]
  exact (reg k t).add_mem (h.regD d (h.exact_regular d hr)) hg

include h d in
theorem residue [CharZero k] :
    ∃ r : F →ₗ[k] k, r (t⁻¹) = 1 ∧ (∀ x : F, r (deriv x) = 0) ∧
      ∀ x ∈ reg k t, r x = 0 := by
  let S := LinearMap.range (D d) ⊔ regular k t
  obtain ⟨r,hr,ht⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[k] k) (h.pole_separate d) 1
  have hz (x : F) (hx : x ∈ S) : r x = 0 := DFunLike.congr_fun hr (⟨x,hx⟩ : S)
  exact ⟨r,ht,fun x => hz _ (Submodule.mem_sup_left ⟨x,rfl⟩),
    fun x hx => hz x (Submodule.mem_sup_right hx)⟩
end EAC.ResultI.Count.HP.Path.Residue.Line
end
