import IU1077MarkedSpin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

def threshold (B : ℕ) := 10000*(A.D+B)

theorem ready {B : ℕ} (l : 50000*(B+1) ≤ m) :
    2*(A.threshold B + 100*(20*A.D)) < A.D*m := by
  have t := Nat.mul_le_mul_left A.D l
  rw [Nat.mul_comm 50000,← Nat.mul_assoc,Nat.mul_succ A.D B] at t
  have r := Nat.mul_le_mul_right B (show 1 ≤ A.D by have := A.margin; omega)
  have := A.margin
  unfold threshold
  omega

variable (hh : W.FourPoint δ) {B : ℕ} (l : 50000*(B+1) ≤ m)

include A hh l
theorem kernel_cut {g : G} (k : g ∈ normalClosure ({t} : Set G)) (n : g ≠ 1) :
    ∃ a r, r ∈ Alphabet.wheel t 1 a ∧ A.threshold B < A.lens a 1 g ∧
      A.lens a r g ≤ 480*A.D := by
  let S := A.turns hh (A.ready l)
  have e : ({t} : Set G) ⊆ S.R 1 := by
    change ({t} : Set G) ⊆ Alphabet.wheel t 1 1
    rw [Alphabet.wheel,pow_one,map_one]
    exact Set.singleton_subset_iff.mpr (mem_zpowers _)
  obtain ⟨a,r,z,b,p⟩ := S.cut_kernel W (A.turns_local hh (A.ready l)) _ e k n
  refine ⟨a,r,z,b,?_⟩
  change A.lens a r g ≤ 24*(20*A.D) at p
  omega

theorem marked_systole {g : G} (k : g ∈ normalClosure ({t} : Set G)) (n : g ≠ 1) :
    B < W.d 1 g := by
  obtain ⟨a,_,_,p,_⟩ := A.kernel_cut hh l k n
  have := A.lens_bound hh a 1 g
  unfold threshold at p
  omega

end
end IU1077.Spin.Marking
