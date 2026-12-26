import Readback1645

/-! Ground input for the Boolean lifting of the two-axis commutation test. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU1645
open Cardinal IU1631
universe u

abbrev GTKey (a : Cardinal.{u}) := Axis.{u} 2 → Color a
abbrev GTBits (a : Cardinal.{u}) := GTKey a → Bool

def GTPow {X : Type u} (mul : X → X → X) (one x : X) : ℕ → X
  | 0 => one
  | n+1 => mul (GTPow mul one x n) x

structure GroundTest (a : Cardinal.{u}) (L : Law) where
  X : Type u
  size : #X ≤ a
  one : X
  inv : GTBits a → X → X
  mul : GTBits a → X → X → X
  R : Color a → X
  S : Color a → X
  rinj : Function.Injective R
  sinj : Function.Injective S
  apart : ∀ i j, R i ≠ S j
  inv_dep : ∀ x, ∃ s : Finset (GTKey a), ∀ σ τ, (∀ i ∈ s, σ i = τ i) → inv σ x = inv τ x
  mul_dep : ∀ x y, ∃ s : Finset (GTKey a), ∀ σ τ, (∀ i ∈ s, σ i = τ i) → mul σ x y = mul τ x y
  assoc : ∀ σ x y z, mul σ (mul σ x y) z = mul σ x (mul σ y z)
  left : ∀ σ x, mul σ one x = x
  right : ∀ σ x, mul σ x one = x
  inverse : ∀ σ x, mul σ (inv σ x) x = one
  center : Set X
  one_mem : one ∈ center
  closed : ∀ σ x y, x ∈ center → y ∈ center → mul σ x y ∈ center
  comm : ∀ σ x y, mul σ (mul σ (mul σ x y) (inv σ x)) (inv σ y) ∈ center
  central : ∀ σ x y, x ∈ center → mul σ x y = mul σ y x
  exponent : ∀ e he, L = Law.exponent e he → ∀ σ x, GTPow (mul σ) one x e = one
  derived : ∀ n hn, L = Law.derived n hn → ∀ σ x, x ∈ center → GTPow (mul σ) one x n = one
  small : ∀ b, L = Law.small b → ∀ x y, x ∈ center → y ∈ center → x = one ∨ y = one ∨ x = y
  four : L = Law.small true → ∀ σ x, GTPow (mul σ) one x 4 = one
  test : ∀ σ x, mul σ (R (x ⟨0⟩)) (S (x ⟨1⟩)) = mul σ (S (x ⟨1⟩)) (R (x ⟨0⟩)) ↔ σ x = true

end IU1645
