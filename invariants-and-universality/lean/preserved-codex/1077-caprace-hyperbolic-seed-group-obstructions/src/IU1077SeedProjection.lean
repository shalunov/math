import IU1077SeedComparison
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

def On (x u y : Seed) := d x u + d u y = d x y
theorem On.rev {x u y} (h : On x u y) : On y u x := by
  unfold On; rw [ds y u,ds u x,ds y x,add_comm]; exact h

theorem On.split {x u y z} (h : On x u y) (a : On u z y) :
    On x z y ∧ On x u z := by
  unfold On at *
  have := dt x z y; have := dt x u z
  omega

def Short (x y : Seed) (k : ℕ) (u : Seed) := f x u + f y u ≤ f x y + k
theorem Short.rev {x y k u} (a : Short x y k u) : Short y x k u := by
  unfold Short; rw [fs y x,add_comm]; exact a

def high (L : ℕ) := 2*(L*(32*L))+16
def Away (x y : Seed) (L : ℕ) (p q : Seed) :=
  ∀ z, On p z q → z ≠ p → z ≠ q → ¬ Short x y (high L) z

theorem Away.rev {x y L p q} (a : Away x y L p q) : Away x y L q p :=
  fun z hz hn he => a z hz.rev he hn

variable {L : ℕ} (pos : 1 ≤ L)
    (cmp : ∀ x y, f x y ≤ L * d x y ∧ d x y ≤ L * f x y)
variable {x y p q : Seed}

include pos cmp in
/-- Off the interval a chunk of 32L word steps changes the signed
projection coordinate by at most 16. -/
theorem drift (h : Away x y L p q) :
    L*(f x q + f y p) ≤ L*(f x p + f y q) + d p q + L*high L := by
  induction hn : d p q using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases e : n ≤ 32*L
    · have a := (cmp p q).1.trans (Nat.mul_le_mul_left L (hn.le.trans e))
      have b := ft x p q
      have c := ft y q p
      rw [fs q p] at c
      have t := Nat.mul_le_mul_left L (show f x q + f y p ≤ f x p + f y q + high L by
        unfold high; omega)
      rw [Nat.mul_add L _ (high L)] at t
      omega
    obtain ⟨u,hu,hq⟩ := seedWords.geodesic p q (32*L) (n-32*L) (by change d p q = _; omega)
    change d p u = _ at hu
    change d u q = _ at hq
    have off := h u (by unfold On; omega)
      (by intro a; rw [a,d0] at hu; omega) (by intro a; rw [a,d0] at hq; omega)
    have g := (cmp p u).1
    rw [hu] at g
    have s := ft y p u
    have b := f4 x u y p
    rw [fs u p,fs u y] at b
    unfold Short high at off
    have bb := Nat.mul_le_mul_left L (show f x u + f y p ≤ f x p + f y u + 16 by
      rcases le_total (f x y + f p u) (f x p + f y u) with hl|hl
      · rw [max_eq_right hl] at b; exact b
      rw [max_eq_left hl] at b; omega)
    have next : Away x y L u q := by
      intro z hz a b'
      have k := On.split (x := p) (u := u) (y := q) (by unfold On; omega) hz
      apply h z k.1 _ b'
      intro he
      have := k.2
      unfold On at this
      rw [he,d0] at this
      omega
    have recu := ih (d u q) (by omega) next rfl
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at bb
    rw [Nat.mul_add,Nat.mul_add] at recu ⊢
    rw [Nat.mul_comm L 16] at bb
    omega

theorem nearest (x y u : Seed) (L : ℕ) :
    ∃ p, On x p u ∧ Short x y (high L) p ∧ Away x y L p u := by
  have exist : ∃ n, ∃ p, On x p u ∧ Short x y (high L) p ∧ d p u = n := by
    refine ⟨_,x,by rw [On,d0,zero_add],?_,rfl⟩
    rw [Short,f0,zero_add,fs]
    omega
  obtain ⟨p,h,a,hp⟩ := Nat.find_spec exist
  refine ⟨p,h,a,fun z hz hn _ he => ?_⟩
  have b := Nat.find_min' exist (m := d z u) ⟨z,(h.split hz).1,he,rfl⟩
  have := show d p z ≠ 0 from fun e => hn (seedWords.d_zero.mp e).symm
  unfold On at hz
  omega

def width (L : ℕ) := 4*(L*high L) + L*32

include pos cmp in
theorem bridge (hp : Short x y (high L) p) (hq : Short x y (high L) q)
    {u} (a : Away x y L p u) (b : Away x y L q u) (h : On p u q) :
    d p q ≤ width L := by
  have drift' {v w : Seed} (c : Away x y L v u) (e : Away x y L w u)
      (hh : On v u w) :
      L*(f x w + f y v) ≤ L*(f x v + f y w) + d v w + 2*(L*high L) := by
    have r := drift pos cmp c
    have s := drift pos cmp e.rev
    rw [Nat.mul_add,Nat.mul_add] at r s ⊢
    unfold On at hh
    omega
  have t := drift' a b h
  have v := drift' b a h.rev
  rw [ds q p] at v
  have i := f4 x y p q
  have j : L*(f x y + f p q) ≤ max (L*(f x p+f y q)) (L*(f x q+f y p)) + L*16 := by
    rw [Nat.mul_max_mul_left,← Nat.mul_add]
    exact Nat.mul_le_mul_left L i
  have t₁ := Nat.mul_le_mul_left L (show f x p + f y p ≤ f x y + high L from hp)
  have t₂ := Nat.mul_le_mul_left L (show f x q + f y q ≤ f x y + high L from hq)
  have := (cmp p q).2
  simp only [Nat.mul_add] at t v j t₁ t₂
  rw [width,Nat.mul_comm L 32]
  rw [Nat.mul_comm L 16] at j
  rcases le_total (L*f x p + L*f y q) (L*f x q + L*f y p) with hl|hl
  · rw [max_eq_right hl] at j; omega
  rw [max_eq_left hl] at j; omega

end
end IU1077.Cap.Development.Radial
