import IU1077SeedHyperbolic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {δ R : ℕ} {y m : Seed}

/-- A midpoint between 1 and a distant element y is translated close to
the same interval by each small element centralizing y. -/
theorem in_strip (hh : seedWords.FourPoint δ) (big : 4*R+4*δ+2 ≤ d 1 y)
    (hm : d 1 m = d 1 y / 2) (hk : On 1 m y)
    {g : Seed} (hc : Commute g y) (hr : d 1 g ≤ R) :
    d 1 (g*m) + d (g*m) y ≤ d 1 y + 4*δ := by
  have a : d g (g*m) = d 1 m := by
    simpa only [mul_one] using seedWords.d_left g 1 m
  have b : d (g*m) (g*y) = d m y := seedWords.d_left g m y
  have c : d g (g*y) = d 1 y := by simpa only [mul_one] using seedWords.d_left g 1 y
  have e : d y (g*y) = d 1 g := by
    rw [hc.eq]
    simpa only [mul_one] using seedWords.d_left y 1 g
  have p := hh 1 (g*m) g y
  change d 1 (g*m) + d g y ≤ max (d 1 g + d (g*m) y) (d 1 y + d (g*m) g) + 2*δ at p
  have s := hh (g*m) y g (g*y)
  change d (g*m) y + d g (g*y) ≤ max (d (g*m) g + d y (g*y)) (d (g*m) (g*y) + d y g) + 2*δ at s
  rw [ds (g*m) g,a] at p s
  rw [c,e,b,ds y g] at s
  have t := dt 1 g y
  have w := dt (g*m) (g*y) y
  rw [ds (g*y) y,b,e] at w
  unfold On at hk
  have s' : d (g*m) y + d 1 y ≤ d m y + d g y + 2*δ :=
    s.trans (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  have p' : d 1 (g*m) + d g y ≤ d 1 y + d 1 m + 2*δ :=
    p.trans (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  omega

theorem strip_card (hh : seedWords.FourPoint δ) (big : 4*R+4*δ+2 ≤ d 1 y)
    {ι : Type} (b : ι → Seed) (inj : Injective b)
    (comm : ∀ i, Commute (b i) y) (small : ∀ i, d 1 (b i) ≤ R) :
    Nat.card ι ≤ (2*R+1)*Nat.card (seedWords.ball (6*δ)) := by
  obtain ⟨m,hm,hn⟩ := seedWords.geodesic 1 y (d 1 y / 2) (d 1 y - d 1 y / 2)
    (by change d 1 y = _; omega)
  change d 1 m = _ at hm
  change d m y = _ at hn
  have dist (i) : d (b i) (b i*m) = d 1 m := by
    simpa only [mul_one] using seedWords.d_left (b i) 1 m
  let k i := d 1 (b i*m)
  have range (i) : d 1 m ≤ k i + R ∧ k i ≤ d 1 m + R := by
    have := dt 1 (b i) (b i*m)
    have a := dt (b i) 1 (b i*m)
    rw [ds (b i) 1] at a
    have := dist i
    have := small i
    unfold k; omega
  have sample (j : ℕ) (hj : j ≤ d 1 y) :
      ∃ a, d 1 a = j ∧ d a y = d 1 y - j :=
    seedWords.geodesic 1 y j (d 1 y - j) (by change d 1 y = _; omega)
  choose a ha using sample
  have valid (i) : k i ≤ d 1 y := by have := range i; omega
  let pt i := a (k i) (valid i)
  have close (i) : d (pt i) (b i*m) ≤ 6*δ := by
    have h₁ := in_strip hh big hm (by unfold On; omega) (comm i) (small i)
    have h₂ := hh (pt i) (b i*m) 1 y
    change d (pt i) (b i*m) + d 1 y ≤
      max (d (pt i) 1 + d (b i*m) y) (d (pt i) y + d (b i*m) 1) + 2*δ at h₂
    have e : d 1 (pt i) = k i ∧ d (pt i) y = d 1 y - k i := ha _ _
    rw [ds (pt i) 1,ds (b i*m) 1,e.1,e.2] at h₂
    have h₃ : d (pt i) (b i*m) + d 1 y ≤ d 1 y + 4*δ + 2*δ :=
      h₂.trans (Nat.add_le_add_right (max_le (by unfold k; omega)
        (by have := valid i; unfold k at this ⊢; omega)) _)
    omega
  let code : ι → Fin (2*R+1) × seedWords.ball (6*δ) := fun i =>
    (⟨k i + R - d 1 m,by have := range i; omega⟩,⟨_,seedWords.d_le.mp (close i)⟩)
  have : Finite (seedWords.ball (6*δ)) := (seedWords.ball_finite _).to_subtype
  rw [← Nat.card_fin (n := 2*R+1),← Nat.card_prod]
  apply Nat.card_le_card_of_injective code
  intro i j e
  have v : k i + R - d 1 m = k j + R - d 1 m := congrArg (fun t => t.1.val) e
  have w : (pt i)⁻¹*(b i*m) = (pt j)⁻¹*(b j*m) := congrArg (fun t => t.2.val) e
  have s : k i = k j := by have := range i; have := range j; omega
  have aeq : pt i = pt j := by unfold pt; simp only [s]
  rw [aeq] at w
  exact inj (mul_right_cancel (mul_left_cancel w))

end
end IU1077.Cap.Development.Radial
