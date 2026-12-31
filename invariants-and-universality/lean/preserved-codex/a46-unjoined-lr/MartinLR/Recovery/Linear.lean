import MartinLR.Recovery.HiddenCone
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

variable {A₁ B₁ A₂ B₂ Q₀ : N M}

def interior (p X Q : N M) := p ≤ X *ₙ Q ∧ p ≤ (IU823FO.cut p X) *ₙ Q
def linear (p X A B : N M) := p *ₙ A +ₙ X *ₙ B
def pad (Q : N M) := ev (ev (eightfold (Q *ₙ Q)))

theorem factor (p X A B : N M) :
    first p A B X = step p *ₙ X +ₙ bump p X *ₙ linear p X A B := by
  change _ +ₙ (bump p X *ₙ (A *ₙ p) +ₙ bump p X *ₙ X *ₙ B) = _
  rw [linear,times_add,times_comm A p,mul_assoc (bump p X) X B]

theorem bump_positive (z : 0 < p) (w : interior p X Q₀) : 0 < bump p X := by
  apply prod_pos
  · apply (total _ _).resolve_left
    intro e
    have v := ll w.1 (on_left _ e)
    rw [times_comm 0,times_zero] at v
    exact nlt v z
  apply (total _ _).resolve_left
  intro e
  have v := ll w.2 (on_left _ e)
  rw [times_comm 0,times_zero] at v
  exact nlt v z

theorem bump_cost (w : interior p X Q₀) :
    ev (ev (step p)) ≤ bump p X *ₙ (p *ₙ pad Q₀) := by
  have t : cube p ≤ bump p X *ₙ (p *ₙ (Q₀ *ₙ Q₀)) := by
    apply ll (on_left p (product w.1 w.2))
    exact .inl (by unfold bump;ac_rfl)
  unfold step pad eightfold
  simp only [even_times]
  have dbl {a b : N M} (e : a ≤ b) : ev a ≤ ev b := sum_mono e e
  exact dbl (dbl (dbl (dbl (dbl t))))

theorem linear_bound (z : 0 < p) (w : interior p X Q₀) (l : X < p)
    (a : A₂ ≤ p) (b : B₂ ≤ p)
    (u : Box p A₁ B₁ Y X) (v : Box p A₂ B₂ Y X) :
    linear p X A₁ B₁ ≤ linear p X A₂ B₂ +ₙ p *ₙ pad Q₀ := by
  have t := u.1
  rw [times_s] at t
  have e := ll t (monoL _ (ll v.2 (cell_width a b l)))
  have f : span p +ₙ step p ≤ bump p X *ₙ (p *ₙ pad Q₀) :=
    ll (sum_mono (le_of_lt (span_lt z)) (leP ..)) (bump_cost w)
  rw [factor,factor,add_assoc,add_assoc] at e
  apply prod_cancel (bump_positive z w)
  rw [times_add]
  exact ll (drop_add e) (monoR _ f)
end Triangle
end MartinLR.Recovery
