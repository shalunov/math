module
public import StrictDistinctTops14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {d n k : ℕ}

/-- A rank-two map failing to be onto on a hyperplane must kill a subspace
entirely contained in that hyperplane. -/
theorem hyper_bad_contains {H : Submodule ℂ (Vec (d+2))} (dim : finrank ℂ H = d+1)
    {A : Rows 2 (d+2)} (ind : Indep A) (bad : H.map (integralRows A) ≠ ⊤) :
    (integralRows A).ker ≤ H := by
  by_contra hn
  let F := integralRows A
  have lt : H < H ⊔ F.ker := lt_of_le_of_ne le_sup_left (fun e => hn (e ▸ le_sup_right))
  have rank := Submodule.finrank_lt_finrank_of_lt lt
  rw [dim] at rank
  have top : H ⊔ F.ker = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have bound := Submodule.finrank_le (H ⊔ F.ker)
    simp at bound ⊢
    omega)
  have full : F.range = ⊤ := LinearMap.range_eq_top.mpr fun y => by
    obtain ⟨z,hz⟩ := ind y
    exact ⟨z,(integralRows_apply A z).trans hz⟩
  apply bad
  have eq := congrArg (Submodule.map F) top
  have kerZero : F.ker.map F = ⊥ := eq_bot_iff.mpr (by rintro y ⟨x,hx,rfl⟩; exact hx)
  rw [Submodule.map_sup,kerZero,sup_bot_eq,Submodule.map_top,full] at eq
  exact eq

def integerDot (a u : Row n) : ℤ := ∑ j, a j * u j
def liftInteger (u : Row n) : Vec n := fun j => u j

theorem lin_integer (a u : Row n) : lin a (liftInteger u) = (integerDot a u : ℂ) := by
  simp [integerDot,liftInteger,lin]

def separatingNormal (A : Rows 2 n) (u : Row n) : Row n :=
  fun j => integerDot (A 1) u * A 0 j - integerDot (A 0) u * A 1 j

theorem separatingNormal_linear (A : Rows 2 n) (u : Row n) (x : Vec n) :
    lin (separatingNormal A u) x =
      (integerDot (A 1) u : ℂ)*lin (A 0) x - (integerDot (A 0) u : ℂ)*lin (A 1) x := by
  simp only [lin,separatingNormal,Int.cast_sub,Int.cast_mul,sub_mul,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]

theorem separatingNormal_nonzero (A : Rows 2 n) (ind : Indep A) (u : Row n)
    (sep : ∃ i, integerDot (A i) u ≠ 0) : separatingNormal A u ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := sep
  have zero (y : Vec 2) : (integerDot (A 1) u : ℂ)*y 0 - (integerDot (A 0) u : ℂ)*y 1 = 0 := by
    obtain ⟨z,hz⟩ := ind y
    have eq := separatingNormal_linear A u z
    rw [h] at eq
    simpa [lin] using (show _ from
      (congrArg (fun f : Vec 2 => (integerDot (A 1) u : ℂ)*f 0 - (integerDot (A 0) u : ℂ)*f 1)
        hz).symm.trans eq.symm)
  fin_cases i
  · have t := zero ![0,1]
    simp at t
    exact hi (by exact_mod_cast t)
  · have t := zero ![1,0]
    simp at t
    exact hi (by exact_mod_cast t)

theorem complex_ker_dim {A : Rows k n} (ind : Indep A) : k + finrank ℂ (integralRows A).ker = n := by
  have full : (integralRows A).range = ⊤ := LinearMap.range_eq_top.mpr fun y => by
    obtain ⟨z,hz⟩ := ind y
    exact ⟨z,(integralRows_apply A z).trans hz⟩
  have h := (integralRows A).finrank_range_add_finrank_ker
  rw [full] at h
  simpa using h

end EAC.ResultI.StrictCone
end
