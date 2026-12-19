module
public import Quotient11
@[expose] public section
noncomputable section
open Set Polynomial Differential
namespace EAC.ResultI.Count.HP.Path.Residue
namespace Line
variable {k F : Type} [Field k] [Field F] [Algebra k F] {t x : F}
    (h : Line k t)

include h in
theorem inj : Function.Injective (aeval t : k[X] →ₐ[k] F) :=
  transcendental_iff_injective.mp h.tr

include h in
theorem nz : t ≠ 0 := by
  intro he
  exact X_ne_zero (R := k) (h.inj (by rw [aeval_X,map_zero,he]))

include h in
theorem val_nz {q : k[X]} (hq : q.eval 0 ≠ 0) : aeval t q ≠ 0 := by
  intro he
  exact hq (by rw [h.inj (he.trans (map_zero _).symm),eval_zero])

/-- Regular at the place t = 0. -/
def reg (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (t : F) : Subring F where
  carrier := {x | ∃ p q : k[X], q.eval 0 ≠ 0 ∧ x * aeval t q = aeval t p}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨p,q,hq,hp⟩ ⟨r,s,hs,hr⟩
    refine ⟨p*s+r*q,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_⟩
    simp only [map_mul,map_add,← hp,← hr]; ring
  mul_mem' := by
    rintro x y ⟨p,q,hq,hp⟩ ⟨r,s,hs,hr⟩
    refine ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_⟩
    simp only [map_mul,← hp,← hr]; ring
  neg_mem' := by
    rintro x ⟨p,q,hq,hp⟩
    exact ⟨-p,q,hq,by rw [map_neg,neg_mul,hp]⟩

theorem reg_pol (t : F) (p : k[X]) : aeval t p ∈ reg k t :=
  ⟨p,1,by simp,by simp⟩

include h in
theorem reg_inv {q : k[X]} (hq : q.eval 0 ≠ 0) : (aeval t q)⁻¹ ∈ reg k t :=
  ⟨1,q,hq,by rw [map_one,inv_mul_cancel₀ (h.val_nz hq)]⟩

include h in
theorem simple_pole : t⁻¹ ∉ reg k t := by
  rintro ⟨p,q,hq,hp⟩
  have e : q = X * p := h.inj (by rw [map_mul,aeval_X,← hp,← mul_assoc,mul_inv_cancel₀ h.nz,one_mul])
  exact hq (by rw [e,eval_mul,eval_X,zero_mul])

theorem factor {q : k[X]} (hq : q ≠ 0) :
    ∃ p : k[X], p.eval 0 ≠ 0 ∧ q = X ^ q.rootMultiplicity 0 * p := by
  obtain ⟨p,e,hn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  rw [map_zero,sub_zero] at e hn
  exact ⟨p,fun he => hn (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])),e⟩

include h in
theorem clear (x : F) : ∃ n : ℕ, t^n*x ∈ reg k t := by
  obtain ⟨p,q,hq,hp⟩ := h.rep x
  obtain ⟨r,hr,he⟩ := factor (q := q) (by intro e; exact hq (by rw [e,map_zero]))
  refine ⟨q.rootMultiplicity 0,p,r,hr,?_⟩
  conv_rhs => rw [← hp,he,map_mul,map_pow,aeval_X]
  ring

variable [Differential F]
def Std (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] [Differential F] (t : F) :=
  ∀ p : k[X], deriv (aeval t p) = aeval t (derivative p)

theorem dt (d : Std k t) : deriv t = 1 := by simpa using d X

theorem dc (d : Std k t) (c : k) : deriv (algebraMap k F c) = 0 := by simpa using d (C c)

include h in
theorem regD (d : Std k t) (hx : x ∈ reg k t) : deriv x ∈ reg k t := by
  obtain ⟨p,q,hq,hp⟩ := hx
  have e := congrArg (deriv (R := F)) hp
  rw [Derivation.leibniz,d q,d p,smul_eq_mul,smul_eq_mul] at e
  have eq : deriv x = (aeval t q)⁻¹ * (aeval t (derivative p) - x * aeval t (derivative q)) := by
    rw [← e,add_sub_cancel_left,inv_mul_cancel_left₀ (h.val_nz hq)]
  rw [eq]
  exact (reg k t).mul_mem (h.reg_inv hq) ((reg k t).sub_mem (reg_pol _ _)
    ((reg k t).mul_mem ⟨p,q,hq,hp⟩ (reg_pol _ _)))
end Line
end EAC.ResultI.Count.HP.Path.Residue
end
