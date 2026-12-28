import IU4102PreparedSplitIndex

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

/-- Freshness concerns whole equivalence classes, so it rules out every
class represented below a given internal bound. -/
structure ProjectClasses (s : Setting M) (i : M.obj) (R : N M → N M → Prop) (mult : Prop) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → N M}, Num A x → Num A y →
    D A (fun t => R (x t) (y t))
  refl : ∀ x, R x x
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  parent : ∀ {x y}, R x y → Siblings M.omega s.P.a s.L s.W i x.v y.v
  fresh : ∀ k b : N M, ∃ l : N M, Siblings M.omega s.P.a s.L s.W i k.v l.v ∧
    ∀ m, m < b → ¬ R l m
  unique : ¬ mult → ∀ {x y}, R x y → x = y
  many : mult → ∀ k b : N M, ∃ l, b ≤ l ∧ R k l

structure ProjectPair (s : Setting M) (i : M.obj) (R T B : N M → N M → Prop)
    (mult₀ mult₁ local₀ local₁ : Prop) : Prop where
  left : ProjectClasses s i R mult₀
  right : ProjectClasses s i T mult₁
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → N M}, Num A x → Num A y →
    D A (fun t => B (x t) (y t))
  send : ∀ {m n t}, R m n → B n t → B m t
  receive : ∀ {m n t}, B m n → T n t → B m t
  first : ∀ {m n t}, B m t → B n t → R m n
  second : ∀ {m n t}, B m n → B m t → T n t
  common : ∀ k b : N M, ∃ m n : N M, Siblings M.omega s.P.a s.L s.W i k.v m.v ∧
    B m n ∧ ∀ l, l < b → ¬ R m l
  all₀ : ¬ local₀ → ∀ m, ∃ n, B m n
  all₁ : ¬ local₁ → ∀ n, ∃ m, B m n
  other₀ : local₀ → ∀ k b : N M, ∃ m : N M, Siblings M.omega s.P.a s.L s.W i k.v m.v ∧
    (¬ ∃ n, B m n) ∧ ∀ l, l < b → ¬ R m l
  other₁ : local₁ → ∀ k b : N M, ∃ n : N M, Siblings M.omega s.P.a s.L s.W i k.v n.v ∧
    (¬ ∃ m, B m n) ∧ ∀ l, l < b → ¬ T n l

end IU4102PreparedSplit
