import MartinLR.Recovery.Arithmetic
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
variable {p q u v h l D L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

/-- At denominator p use the product x(p-x), retaining the full
integer precision. In the first coordinate the gate is x. Later
coordinates use the original first numerator as a constant. -/
def bump (p X : N M) := X *ₙ IU823FO.cut p X

def gated (p : N M) (g : Option (N M)) (X : N M) :=
  bump p X *ₙ g.getD X

def correction (p A B : N M) (g : Option (N M)) (X : N M) :=
  bump p X *ₙ (A *ₙ p) +ₙ gated p g X *ₙ B

def image (p A B : N M) (g : Option (N M)) (X : N M) :=
  step p *ₙ X +ₙ correction p A B g X

def ValidGate (p : N M) (g : Option (N M)) := ∀ c, g = some c → c ≤ p

theorem slack (a : X ≤ p) : IU823FO.cut p X ≤ p :=
  by
  have h := leQ X (IU823FO.cut p X)
  rwa [fill a] at h

theorem bump_box (a : X ≤ p) : bump p X ≤ p *ₙ p := product a (slack a)

theorem bump_balance (e : Y = X +ₙ D) (l : Y ≤ p) :
    bump p Y +ₙ X *ₙ D = bump p X +ₙ IU823FO.cut p Y *ₙ D := by
  obtain ⟨w,rfl⟩ := apart l
  subst Y
  unfold bump
  rw [Exit.cut_plus,add_assoc X D w,Exit.cut_plus,add_times,times_add]
  ac_rfl

theorem bump_steps (e : Y = X +ₙ D) (l : Y ≤ p) :
    bump p Y ≤ bump p X +ₙ p *ₙ D ∧ bump p X ≤ bump p Y +ₙ p *ₙ D := by
  have t := bump_balance e l
  exact ⟨mul_drop t (on_left _ (slack l)),mul_drop t.symm
    (on_left _ (ll (by rw [e];exact leP ..) l))⟩

theorem cubic_balance (e : Y = X +ₙ D) (l : Y ≤ p) :
    gated p none Y +ₙ X *ₙ X *ₙ D =
      gated p none X +ₙ (Y +ₙ X) *ₙ IU823FO.cut p Y *ₙ D := by
  obtain ⟨w,rfl⟩ := apart l
  subst Y
  simp only [gated,Option.getD,bump,Exit.cut_plus]
  rw [add_assoc X D w,Exit.cut_plus]
  simp only [times_add,add_times]
  ac_rfl

theorem cubic_gain (e : X ≤ Y) (l : Y ≤ p) :
    (Y +ₙ X) *ₙ IU823FO.cut p Y ≤ p *ₙ p := by
  obtain ⟨w,rfl⟩ := apart l
  rw [Exit.cut_plus]
  apply ll (on_left w (monoR Y e))
  rw [add_times,times_add _ Y w,add_times Y w Y,add_times Y w w]
  have a := sum_mono (leQ (Y *ₙ Y) (w *ₙ Y)) (leP (Y *ₙ w) (w *ₙ w))
  rw [times_comm w Y] at a ⊢
  exact a

theorem gated_steps {g : Option (N M)} (b : ValidGate p g)
    (e : Y = X +ₙ D) (l : Y ≤ p) :
    gated p g Y ≤ gated p g X +ₙ p *ₙ p *ₙ D ∧
    gated p g X ≤ gated p g Y +ₙ p *ₙ p *ₙ D := by
  cases g with
  | none =>
    have t := cubic_balance e l
    have u : X ≤ Y := by rw [e];exact leP ..
    have v := ll u l
    exact ⟨mul_drop t (on_left _ (cubic_gain u l)),
      mul_drop t.symm (on_left _ (product v v))⟩
  | some c =>
    have h : p *ₙ D *ₙ c ≤ p *ₙ p *ₙ D := by
      rw [mul_assoc, times_comm D, ←mul_assoc]
      exact on_left D (on_right p (b _ rfl))
    have lift (x y) (a : x ≤ y +ₙ p *ₙ D) : x *ₙ c ≤ y *ₙ c +ₙ p *ₙ p *ₙ D := by
      apply ll (on_left c a)
      rw [add_times]
      exact monoR _ h
    exact ⟨lift _ _ (bump_steps e l).1,lift _ _ (bump_steps e l).2⟩

theorem correction_step {g : Option (N M)} (a : u ≤ p) (b : v ≤ p)
    (t : bump p X ≤ bump p Y +ₙ p *ₙ D)
    (j : gated p g X ≤ gated p g Y +ₙ p *ₙ p *ₙ D) :
    correction p u v g X ≤ correction p u v g Y +ₙ ev (cube p) *ₙ D := by
  apply ll (sum_mono (on_left (u *ₙ p) t) (on_left v j))
  unfold correction
  rw [add_times,add_times _ _ v,even_prod]
  have w : p *ₙ D *ₙ (u *ₙ p) ≤ cube p *ₙ D := by
    apply ll (on_right _ (on_left _ a))
    exact .inl (by unfold cube;ac_rfl)
  have z : p *ₙ p *ₙ D *ₙ v ≤ cube p *ₙ D := by
    apply ll (on_right _ b)
    exact .inl (by unfold cube;ac_rfl)
  apply ll (sum_mono (monoR _ w) (monoR _ z))
  exact .inl (by unfold ev;ac_rfl)

/-- Exact secant bounds 6/8 and 10/8, valid also for the moving gate. -/
theorem secant {g : Option (N M)} (a : u ≤ p) (b : v ≤ p)
    (q : ValidGate p g) (e : Y = X +ₙ D) (l : Y ≤ p) :
    image p u v g X +ₙ sixfold (cube p) *ₙ D ≤ image p u v g Y ∧
    image p u v g Y ≤ image p u v g X +ₙ tenfold (cube p) *ₙ D := by
  obtain ⟨c,d⟩ := bump_steps e l
  obtain ⟨m,n⟩ := gated_steps q e l
  have z : step p *ₙ Y = step p *ₙ X +ₙ step p *ₙ D := by rw [e,times_add]
  unfold image
  rw [z]
  constructor
  · apply ll (monoL _ (monoR _ (correction_step a b d n)))
    rw [full p,add_times _ _ D]
    exact .inl (by ac_rfl)
  apply ll (monoR _ (correction_step a b c m))
  rw [tenfold,add_times]
  unfold step
  exact .inl (by ac_rfl)
end Triangle
end MartinLR.Recovery
