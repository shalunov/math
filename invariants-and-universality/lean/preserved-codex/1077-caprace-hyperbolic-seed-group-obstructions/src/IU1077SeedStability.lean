import IU1077SeedProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {L : ℕ} (pos : 1 ≤ L)
    (cmp : ∀ x y, f x y ≤ L * d x y ∧ d x y ≤ L * f x y)
variable {x y u : Seed}

def error (L) := high L + 2*(L * width L)

include pos cmp in
theorem stable (h : On x u y) : Short x y (error L) u := by
  obtain ⟨p,hp,sp,a⟩ := nearest x y u L
  obtain ⟨q,hq,sq,b⟩ := nearest y x u L
  have e : On p u q := by
    unfold On at *
    have := dt x p q
    have := dt x q y
    have := dt p u q
    rw [ds y q,ds y u,ds q u] at hq
    omega
  have s := bridge pos cmp sp sq.rev a (fun z g t r l => b z g t r l.rev) e
  have t := (cmp p u).1.trans (Nat.mul_le_mul_left L (show d p u ≤ width L by
    unfold On at e; omega))
  have := ft x p u
  have := ft y p u
  unfold Short at *
  unfold error
  omega

theorem cross_coord (p q : Seed → ℕ) (hp : p x ≤ q x) (hq : q y ≤ p y)
    (step : ∀ a b, d a b = 1 → q a + p b ≤ p a + q b + L) :
    ∃ u, On x u y ∧ p u ≤ q u ∧ q u ≤ p u + L := by
  induction hn : d x y generalizing x with
  | zero =>
    obtain rfl := seedWords.d_zero.mp hn
    exact ⟨_,by rw [On,d0],hp,by omega⟩
  | succ n ih =>
    obtain ⟨a,t,e⟩ := seedWords.geodesic x y 1 n (by change d x y = _; omega)
    change d x a = 1 at t
    change d a y = n at e
    by_cases k : p a ≤ q a
    · obtain ⟨u,g,l,r⟩ := ih k e
      exact ⟨_,(On.split (x := x) (by unfold On; omega) g).1,l,r⟩
    have := step _ _ t
    exact ⟨x,by rw [On,d0,zero_add],hp,by omega⟩

include cmp in
theorem small_step {a b} (h : d a b = 1) : f a b ≤ L :=
  (cmp a b).1.trans (by rw [h,mul_one])

include cmp in
theorem seek (x y : Seed) (n : ℕ) (hn : n ≤ f x y) :
    ∃ v, On x v y ∧ f x v ≤ n ∧ n ≤ f x v + L := by
  apply cross_coord (f x) (fun _ => n) (by rw [f0]; omega) hn
  intro a b h
  have := small_step cmp h
  have := ft x a b
  omega

def loss (L k : ℕ) := 2*(L*(k + error L + L + 16))

include pos cmp in
theorem recover {k} (s : Short x y k u) :
    d x u + d y u ≤ d x y + loss L k := by
  obtain ⟨v,hv,e₁,e₂⟩ := seek cmp x y (min (f x u) (f x y)) (min_le_right _ _)
  have sv := stable pos cmp hv
  have l := f4 x y u v
  unfold Short at s sv
  have b : f u v ≤ k + error L + L + 16 := by
    rcases le_total (f x u + f y v) (f x v + f y u) with h|h
    · rw [max_eq_right h] at l; omega
    rw [max_eq_left h] at l; omega
  have g := (cmp u v).2.trans (Nat.mul_le_mul_left L b)
  have a := dt x v u
  have c := dt y v u
  rw [ds v u] at a c
  rw [ds y v] at c
  unfold On at hv
  unfold loss
  omega

end
end IU1077.Cap.Development.Radial
