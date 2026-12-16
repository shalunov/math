module

public import RepairPhysical

@[expose] public section

/-! Every unit vector occurs without even a phase as the distinguished
column of a unitary. A rank-one Householder update uses no basis-choice
axioms beyond the finite computational basis. -/
open Matrix Finset
noncomputable section
namespace Marginal.Physical
variable {H : Type} [Fintype H] [DecidableEq H] [Zero H]

def pureProjector (v : H → ℂ) : Matrix H H ℂ :=
  Matrix.of fun a b => v a * star (v b)

lemma self_projector (v : H → ℂ) : (pureProjector v)ᴴ = pureProjector v := by
  ext i j
  simp [pureProjector,mul_comm]

lemma square_projector (v : H → ℂ) :
    pureProjector v * pureProjector v = (∑ j, star (v j) * v j) • pureProjector v := by
  ext i k
  simp only [pureProjector,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl;intro j _
  ring

lemma householder {v : H → ℂ} (h : ∑ j, star (v j) * v j = 1) (hv : v 0 ≠ 1) :
    ∃ W : Matrix H H ℂ, Wᴴ * W = 1 ∧ ∀ j, W j 0 = v j := by
  let w := fun j => (if j=0 then 1 else 0) - v j
  let c : ℂ := 1 - star (v 0)
  have hc' : star c = 1 - v 0 := by simp [c]
  have hn' : star c ≠ 0 := by rw [hc'];exact sub_ne_zero.mpr (Ne.symm hv)
  have hn : c ≠ 0 := fun e => hn' (by rw [e,star_zero])
  have hw : ∑ j, star (w j) * w j = c + star c := by
    have elt (j : H) : star (w j) * w j =
        star (v j)*v j + (if j=0 then (1-star (v 0)-v 0) else 0) := by
      by_cases hj : j=0
      · subst j;simp [w];ring
      · simp [w,hj]
    simp only [elt,sum_add_distrib,h,sum_ite_eq',mem_univ,ite_true,hc']
    unfold c
    ring
  refine ⟨1 - c⁻¹ • pureProjector w,?_,?_⟩
  · rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,self_projector,
      sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      square_projector,hw,star_inv₀,smul_smul,smul_smul]
    have hh : (star c)⁻¹ * c⁻¹ * (c + star c) = c⁻¹ + (star c)⁻¹ := by
      field_simp;ring
    rw [hh,add_smul]; abel
  · intro j
    have hh : star (w 0) = c := by simp [w,c]
    simp only [Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,pureProjector,
      Matrix.of_apply,hh,smul_eq_mul]
    rw [mul_left_comm,inv_mul_cancel₀ hn,mul_one]
    unfold w
    ring

lemma basis_from_vector {v : H → ℂ} (h : ∑ j, star (v j)*v j = 1) :
    ∃ W : Matrix H H ℂ, Wᴴ * W = 1 ∧ ∀ j, W j 0 = v j := by
  by_cases hv : v 0 = 1
  · have h' : ∑ j, star ((-v) j) * (-v) j = 1 := by simpa using h
    obtain ⟨W,hW,hc⟩ := householder h' (by simp [hv];norm_num)
    exact ⟨-W,by simp [hW],fun j => by simp [hc]⟩
  exact householder h hv

lemma reset_is_projector (W : Matrix H H ℂ) : resetGate W 0 = pureProjector (fun j => W j 0) := by
  ext i j
  rw [resetGate,Matrix.mul_apply,sum_eq_single 0]
  · simp [pureProjector]
  · intro k _ hk
    simp [hk]
  · simp

#print axioms basis_from_vector
#print axioms reset_is_projector
end Marginal.Physical
end
