module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Elimination by polynomial identities. No division and no extra assumptions
on leading coefficients or auxiliary resultants are needed for necessity. -/

namespace Steiner.Elim

variable {R : Type*} [CommRing R]

def E (a b h d x y : R) := a*x^2 + b*y^2 + h*x*y + d*(x+y-1)
def A (a d x : R) := a*x^2+d*(x-1)
def B (h d x : R) := h*x+d

def g₂ (k Bk Ax u w : R) := k*w^2 + Bk*u*w + Ax*u^2
def g₁ (k Bk Ax u v w b : R) := 2*k*w*b + Bk*(u*b+v*w) + 2*Ax*u*v
def g₀ (k Bk Ax v b : R) := k*b^2 + Bk*v*b + Ax*v^2
def tail (j Bj Ax c₂ c₁ c₀ : R) :=
  let r := j*c₁ - Bj*c₂
  let t := j*c₀ - Ax*c₂
  j*t^2 - Bj*r*t + Ax*r^2

def eliminant (i j k h m n d x : R) :=
  let ax := A i d x
  let bk := B m d x
  let v := -m*x
  let w := h*x
  let b := 2*ax+d
  tail j (B h d x) ax (g₂ k bk ax n w) (g₁ k bk ax n v w b) (g₀ k bk ax v b)

lemma eliminateOne {k Bk Ax z P Q : R}
    (he : k*z^2 + Bk*z + Ax = 0) (hz : P*z = Q) :
    k*Q^2 + Bk*P*Q + Ax*P^2 = 0 := by
  rw [← hz]
  linear_combination P^2*he

lemma collect {k Bk Ax u v w b y : R}
    (he : k*(w*y+b)^2 + Bk*(u*y+v)*(w*y+b) + Ax*(u*y+v)^2 = 0) :
    g₂ k Bk Ax u w * y^2 + g₁ k Bk Ax u v w b * y + g₀ k Bk Ax v b = 0 := by
  unfold g₂ g₁ g₀
  linear_combination he

lemma eliminateTwo {j Bj Ax c₂ c₁ c₀ y : R}
    (ey : j*y^2 + Bj*y + Ax = 0)
    (eg : c₂*y^2 + c₁*y + c₀ = 0) :
    tail j Bj Ax c₂ c₁ c₀ = 0 := by
  have h : (j*c₁ - Bj*c₂)*y = -(j*c₀ - Ax*c₂) := by
    linear_combination j*eg - c₂*ey
  unfold tail
  linear_combination eliminateOne ey h

theorem eliminate {i j k h m n d x y z : R}
    (e₁ : E i j h d x y = 0) (e₂ : E i k m d x z = 0) (e₃ : E j k n d y z = 0) :
    eliminant i j k h m n d x = 0 := by
  unfold E at e₁ e₂ e₃
  have ey : j*y^2 + B h d x*y + A i d x = 0 := by
    unfold B A; linear_combination e₁
  have ez : k*z^2 + B m d x*z + A i d x = 0 := by
    unfold B A; linear_combination e₂
  have ep : (n*y+ -m*x)*z = h*x*y+(2*A i d x+d) := by
    unfold A; linear_combination e₃ - e₁ - e₂
  exact eliminateTwo ey (collect (eliminateOne ez ep))

def octic (x : R) :=
  278178577766359020576000000000*x^8
  + 150687801298161634074624000000*x^7
  + 288477292113395676547706880000*x^6
  + 123257859382546820829020160000*x^5
  + 97927466950122764093245440000*x^4
  + 22679176524054222796554240000*x^3
  - 26952292738273513995141120000*x^2
  - 4086496957559549106585600000*x
  + 1754052520663380108902400000

theorem expand (x : R) : eliminant 2125 2125 2125 (-1158) 1208 3912 288 x = octic x := by
  unfold eliminant tail g₂ g₁ g₀ A B octic
  ring

theorem octic_root {x y z : R}
    (e₁ : E 2125 2125 (-1158) 288 x y = 0)
    (e₂ : E 2125 2125 1208 288 x z = 0)
    (e₃ : E 2125 2125 3912 288 y z = 0) :
    octic x = 0 := by
  rw [← expand]
  exact eliminate e₁ e₂ e₃

end Steiner.Elim
