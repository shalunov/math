import NTNMatch

/-! Density bounds for increasing matches through a sequence of distinct
pattern ranks. The bounds apply to any ordered subsequences. -/
noncomputable section
namespace ToralAbC.Nested.Slide
open Symbolic Feldman

theorem mono {x : ℕ → ℕ} {i j m : ℕ}
    (hx : ∀ k < m, x k < x (k+1)) (hi : i ≤ j) (hj : j ≤ m) : x i ≤ x j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hx _ (by omega)).le

theorem submatch {s t N : ℕ} (hs : 8 ≤ s) (ht : 0 < t) {r q : Fin N} (hne : r ≠ q)
    {f g : ℕ → ℕ} {x y : ℕ → ℕ} {m a b : ℕ}
    (hx : ∀ i < m, x i < x (i+1)) (hy : ∀ i < m, y i < y (i+1))
    (he : ∀ i ≤ m, f (x i) = g (y i)) (ha : a ≤ b) (hb : b ≤ m)
    (hx' : x a/span s N t=x b/span s N t) (hy' : y a/span s N t=y b/span s N t)
    (hf : At s t r f (span s N t*(x a/span s N t)))
    (hg : At s t q g (span s N t*(y a/span s N t))) :
    s*(b-a+1)+x a+y a ≤ x b+y b+span s N t := by
  let C := span s N t
  have hc : 0 < C := Nat.mul_pos (pow_pos (by omega) _) ht
  have part (u : ℕ → ℕ) (hu : ∀ i < m, u i < u (i+1))
      (hu' : u a/C = u b/C) (i : ℕ) (hi : i ≤ b-a) :
      C*(u a/C) ≤ u (a+i) ∧ u (a+i)-C*(u a/C) < C := by
    have h₁ := (Nat.mul_div_le (u a) C).trans (mono hu (show a ≤ a+i by omega) (by omega))
    have h₂ := mono hu (show a+i ≤ b by omega) hb
    have h₃ := Nat.div_add_mod (u b) C
    rw [← hu'] at h₃
    have h₄ := Nat.mod_lt (u b) hc
    omega
  let X := C*(x a/C)
  let Y := C*(y a/C)
  have px := part x hx hx'
  have py := part y hy hy'
  have hh := rate hs ht r q hne (fun i => x (a+i)-X) (fun i => y (a+i)-Y) (b-a)
    (fun i hi => by
      have h₁ : X ≤ x (a+i) := (px i hi.le).1
      have := hx (a+i) (by omega)
      rw [← add_assoc];omega)
    (fun i hi => by
      have h₁ : Y ≤ y (a+i) := (py i hi.le).1
      have := hy (a+i) (by omega)
      rw [← add_assoc];omega)
    (fun i hi => by
      rw [← hf _ (px i hi).2,← hg _ (py i hi).2,
        Nat.add_sub_of_le (px i hi).1,Nat.add_sub_of_le (py i hi).1]
      exact he _ (by omega))
  simp only [add_zero,Nat.add_sub_of_le ha] at hh
  have h₁ : X ≤ x a := Nat.mul_div_le _ _
  have h₂ : Y ≤ y a := Nat.mul_div_le _ _
  have h₃ := mono hx ha hb
  have h₄ := mono hy ha hb
  omega

theorem density {s t N k : ℕ} (hs : 8 ≤ s) (ht : 0 < t)
    (hk : span s N t ≤ k) {f g : ℕ → ℕ}
    (hgrid : ∀ i < k, ∀ j < k, ∃ r q : Fin N, r ≠ q ∧
      At s t r f (span s N t*(i/span s N t)) ∧ At s t q g (span s N t*(j/span s N t)))
    (x y : ℕ → ℕ) (m : ℕ)
    (hx : ∀ i < m, x i < x (i+1)) (hy : ∀ i < m, y i < y (i+1))
    (hend : x m < k) (hend' : y m < k)
    (he : ∀ i ≤ m, f (x i) = g (y i)) :
    s*(m+1) ≤ 5*k := by
  let C := span s N t
  have hc : 0 < C := Nat.mul_pos (pow_pos (by omega) _) ht
  have hh := accumulate (s := s) hc x y m hx hy (by
    intro a b ha hb h₁ h₂
    obtain ⟨r,q,hne,hf,hg⟩ := hgrid (x a) ((mono hx (ha.trans hb) le_rfl).trans_lt hend)
      (y a) ((mono hy (ha.trans hb) le_rfl).trans_lt hend')
    exact submatch hs ht hne hx hy he ha hb h₁ h₂ hf hg)
  rw [mul_add C,mul_one,mul_add C] at hh
  change C ≤ k at hk
  have h₁ := Nat.mul_div_le (x m) C
  have h₂ := Nat.mul_div_le (y m) C
  omega

end ToralAbC.Nested.Slide
