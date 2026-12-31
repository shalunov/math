import MartinLR.Recovery.Linear
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

variable {A₁ B₁ A₂ B₂ Q₀ D : N M}

def radius (Q : N M) := Q *ₙ ev (pad Q)
def joint (Q : N M) := pad Q +ₙ radius Q

theorem second_bound (e : Y = X +ₙ D) (d : 0 < D) (r : p ≤ D *ₙ Q₀)
    (u : linear p X A₂ B₂ ≤ linear p X A₁ B₁ +ₙ p *ₙ pad Q₀)
    (v : linear p Y A₁ B₁ ≤ linear p Y A₂ B₂ +ₙ p *ₙ pad Q₀) :
    B₁ ≤ B₂ +ₙ radius Q₀ := by
  let C := linear p X A₁ B₁ +ₙ linear p X A₂ B₂
  have y (a b : N M) : linear p Y a b = linear p X a b +ₙ D *ₙ b := by
    rw [linear,linear,e,add_times,add_assoc]
  rw [y,y] at v
  have t := sum_mono u v
  have w : C +ₙ D *ₙ B₁ ≤ C +ₙ (D *ₙ B₂ +ₙ p *ₙ ev (pad Q₀)) := by
    rw [even_times,ev]
    exact ll (.inl (by unfold C;ac_rfl)) (ll t (.inl (by unfold C;ac_rfl)))
  apply prod_cancel d
  rw [times_add,radius,←mul_assoc D Q₀]
  exact ll (drop_add w) (monoR _ (on_left _ r))

theorem first_bound (z : 0 < p) (l : X ≤ p)
    (u : linear p X A₁ B₁ ≤ linear p X A₂ B₂ +ₙ p *ₙ pad Q₀)
    (v : B₂ ≤ B₁ +ₙ radius Q₀) :
    A₁ ≤ A₂ +ₙ joint Q₀ := by
  apply prod_cancel z
  apply sum_cancel_right (p:=X *ₙ B₁)
  have a := ll (on_right X v) (show X *ₙ (B₁ +ₙ radius Q₀) ≤ X *ₙ B₁ +ₙ p *ₙ radius Q₀ by
    rw [times_add]
    exact monoR _ (on_left _ l))
  apply ll u
  apply ll (monoL _ (monoR _ a))
  rw [joint,times_add,times_add]
  exact .inl (by ac_rfl)

theorem joint_bound (z : 0 < p) (l : X < p) (m : Y < p)
    (h : interior p X Q₀) (g : interior p Y Q₀) (e : Y = X +ₙ D)
    (d : 0 < D) (r : p ≤ D *ₙ Q₀)
    (a : A₁ ≤ p) (b : B₁ ≤ p) (a' : A₂ ≤ p) (b' : B₂ ≤ p)
    (u : Box p A₁ B₁ L X) (v : Box p A₂ B₂ L X)
    (w : Box p A₁ B₁ R Y) (q : Box p A₂ B₂ R Y) :
    A₁ ≤ A₂ +ₙ joint Q₀ ∧ B₁ ≤ B₂ +ₙ joint Q₀ := by
  have t := linear_bound z h l a' b' u v
  have s := second_bound e d r t (linear_bound z g m a b q w)
  have n := second_bound e d r (linear_bound z h l a b v u) (linear_bound z g m a' b' w q)
  exact ⟨first_bound z (le_of_lt l) t s,ll n (monoR _ (leQ ..))⟩
end Triangle
end MartinLR.Recovery
