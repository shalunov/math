import IU1077RecordExtension
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

open Spin
variable {δ m B : ℕ} {t : L.Q} (A : Marking (metric L) δ m t)
  (hh : (metric L).FourPoint δ) (l : 50000*(B+1) ≤ m)
include A hh l
theorem word_rotation : Nonempty (Rotation (metric L) t 1) := by
  have big : 2*(0+100*(20*A.D)) < A.D*m := by have := A.ready l; omega
  have reg : ¬ IsOfFinOrder t := by
    intro bad
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp bad
    have b := A.long_shift (Int.ofNat_ne_zero.mpr hn.ne') 0
    rw [zpow_natCast,e,one_mul,(metric L).d_zero.mpr rfl] at b
    omega
  refine ⟨A.turns hh big,rfl,A.turns_local hh big,by rwa [pow_one],?_⟩
  intro a e
  have mem : t ∈ wheel t 1 a := by
    change wheel t 1 1 = wheel t 1 a at e
    rw [← e,wheel_origin,pow_one]
    exact mem_zpowers _
  have ne : t ≠ 1 := fun z => reg (by rw [z]; exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,pow_one _⟩)
  have b := A.jump_lower mem ne 1
  by_contra bad
  have off : (1 : L.Q) ∉ track t a := by
    change a⁻¹*1 ∉ zpowers t
    rwa [mul_one,inv_mem_iff]
  have nt : t*1 ∈ A.rail 1 := by
    refine ⟨0+(1:ℤ)*m,?_⟩
    dsimp only
    rw [A.seq.periodic,A.seq.zero,one_mul,zpow_one]
  have u := A.separated off (A.origin 1) nt
  omega

end
end IU1077.Cap.Filling
