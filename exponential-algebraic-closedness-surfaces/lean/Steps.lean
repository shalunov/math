module
public import Translates
@[expose] public section
noncomputable section
open Set MvPolynomial Submodule
namespace EAC.ResultI.Count

theorem turn_ne : turn ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero

theorem parallel (Q : Bi) (x y u v r s c d : ℂ) (he : c*s-d*r=1)
    (h : ∀ z : ℂ, bi Q (u + z*(r*turn)) (v + z*(s*turn)) = 0) :
    bi Q (x + (s*u-r*v-(s*x-r*y))*c) (y + (s*u-r*v-(s*x-r*y))*d) = 0 := by
  specialize h ((d*(u-x)-c*(v-y))/turn)
  rw [mul_comm r turn,mul_comm s turn,← mul_assoc,div_mul_cancel₀ _ turn_ne,
    ← mul_assoc,div_mul_cancel₀ _ turn_ne] at h
  convert h using 2
  · linear_combination (u-x) * he
  · linear_combination (v-y) * he

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {a b : Row n} {Q : Bi}

theorem perp (hm : Minor a b) {r s : ℤ} (hne : r ≠ 0 ∨ s ≠ 0) :
    (fun i => s * a i - r * b i) ≠ (0 : Row n) := by
  obtain ⟨i,j,h⟩ := hm
  intro hz
  have e (k : Fin n) : s * a k - r * b k = 0 := congrFun hz k
  rcases hne with hn|hn
  · apply (mul_ne_zero hn (sub_ne_zero.mpr h))
    linear_combination a j * e i - a i * e j
  · apply (mul_ne_zero hn (sub_ne_zero.mpr h))
    linear_combination b j * e i - b i * e j

def tr (q : (Point n → ℂ) →ₐ[ℂ] K) (a b : Row n) (Q : Bi) (r s : ℤ) (k : ℕ) :=
  bi Q (form q a 0 + algebraMap ℂ (Aff q) (k*(r*turn)))
       (form q b 0 + algebraMap ℂ (Aff q) (k*(s*turn)))

theorem at_tr {x e} (he : At q x e) (a b : Row n) (Q : Bi) (r s : ℤ) (k : ℕ) :
    e (tr q a b Q r s k) =
    bi Q (lin a x + k*(r*turn)) (lin b x + k*(s*turn)) := by
  simp only [tr,bi_hom,map_add,at_form he,sub_zero,AlgHom.commutes]
  rfl

theorem breaks (hq : Generic V q) (hf : Free V) (hm : Minor a b)
    (hQ : Q ≠ 0) {r s : ℤ} (hne : r ≠ 0 ∨ s ≠ 0) :
    ∃ k, tr q a b Q r s k ≠ 0 := by
  by_contra! hall
  obtain ⟨c,d,he⟩ : ∃ c d : ℂ, c*s - d*r = 1 := by
    rcases hne with hn|hn
    · exact ⟨0,-(r : ℂ)⁻¹,by simp [show (r : ℂ) ≠ 0 by exact_mod_cast hn]⟩
    · exact ⟨(s : ℂ)⁻¹,0,by simp [show (s : ℂ) ≠ 0 by exact_mod_cast hn]⟩
  apply hQ
  apply MvPolynomial.funext
  intro f
  rw [map_zero]
  let x := f false
  let y := f true
  have hh : bi Q x y = eval f Q := by
    rw [bi,aeval_eq_eval,show (fun i : Bool => if i then y else x) = f by funext i; cases i <;> rfl]
  rw [← hh]
  let l := fun i => s * a i - r * b i
  let S := (fun p : Point n => lin l p.1) '' V
  have hi : S.Infinite := infinite_values hq hf (perp hm hne)
  let g : ℂ → ℂ := fun w => w - (s*x-r*y)
  have hg : (g '' S).Infinite := hi.image (show Function.Injective g from
    fun _ _ h => sub_left_inj.mp h).injOn
  have hh' : ∀ w ∈ g '' S, bi Q (x + w*c) (y + w*d) = 0 := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    have hlin : lin l p.1 = s*lin a p.1 - r*lin b p.1 := by
      simp [lin,l,Finset.mul_sum,sub_mul,mul_assoc,Finset.sum_sub_distrib]
    simp only [g,hlin]
    apply parallel _ _ _ _ _ _ _ _ _ he
    apply line_zero _ _ _ _ _ (infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
    rintro _ ⟨k,rfl⟩
    obtain ⟨e,he'⟩ := at_point hq hp
    rw [← at_tr he',hall,map_zero]
  simpa using line_zero _ _ _ _ _ hg hh' 0

end EAC.ResultI.Count
end
