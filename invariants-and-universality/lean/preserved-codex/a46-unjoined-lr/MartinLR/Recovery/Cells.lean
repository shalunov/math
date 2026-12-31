import MartinLR.Recovery.Slope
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

def first (p A B X : N M) := image p A B none X

def Box (p A B Y X : N M) :=
  first p A B X ≤ step p *ₙ S Y ∧ step p *ₙ Y ≤ first p (S A) (S B) (S X)

theorem moving (p : N M) : ValidGate p none := fun _ e => nomatch e

theorem first_mono (a : u ≤ p) (b : v ≤ p) (e : X ≤ Y) (l : Y ≤ p) :
    first p u v X ≤ first p u v Y := by
  obtain ⟨k,w⟩ := apart e
  exact ll (leP _ _) (secant a b (moving p) w l).1

theorem first_strict (z : 0 < p) (a : u ≤ p) (b : v ≤ p) (e : X < Y) (l : Y ≤ p) :
    first p u v X < first p u v Y := by
  have w := (secant a b (moving p) (X:=X) (D:=1)
    (show S X = X +ₙ 1 by rw [show (1:N M) = S 0 from rfl,ps,p0]) (ll (Sle.mpr e) l)).1
  rw [times_comm _ 1,unit_times] at w
  have h : 0 < sixfold (cube p) := tll (tll (prod_pos (prod_pos z z) z)
    (leP _ _)) (leQ _ _)
  apply tll _ (ll w (first_mono a b (Sle.mpr e) l))
  simpa only [p0,first] using strictR (first p u v X) h

theorem coeff_mono (p X : N M) (a : u ≤ L) (b : v ≤ R) :
    first p u v X ≤ first p L R X :=
  monoR _ (sum_mono (on_right _ (on_left p a)) (on_right _ b))

theorem first_zero (p A B : N M) : first p A B 0 = 0 := by
  have z (x : N M) : 0 *ₙ x = 0 := by rw [times_comm,times_zero]
  simp only [first,image,correction,gated,bump,z,times_zero,p0]

theorem first_end (p A B : N M) : first p A B p = step p *ₙ p := by
  have z (x : N M) : 0 *ₙ x = 0 := by rw [times_comm,times_zero]
  simp only [first,image,correction,gated,bump,(cut_le _ _).mpr (refl p),z,times_zero,p0]

theorem coeff_cost (p A B X : N M) (l : X ≤ p) :
    first p (S A) (S B) X ≤ first p A B X +ₙ ev (cube p) := by
  unfold first image correction
  rw [times_comm (S A) p,times_s,times_comm p A,times_add,times_s]
  apply ll (monoR _ (sum_mono (monoR _ (on_left p (bump_box l)))
    (monoR _ (product (bump_box l) l))))
  exact .inl (by unfold ev cube;ac_rfl)

def span (p : N M) := tenfold (cube p) +ₙ ev (cube p)

theorem cell_width (a : u ≤ p) (b : v ≤ p) (l : X < p) :
    first p (S u) (S v) (S X) ≤ first p u v X +ₙ span p := by
  have e := (secant a b (moving p) (X:=X) (D:=1)
    (show S X = X +ₙ 1 by rw [show (1:N M) = S 0 from rfl,ps,p0]) (Sle.mpr l)).2
  rw [times_comm _ 1,unit_times] at e
  apply ll (coeff_cost p u v _ (Sle.mpr l))
  exact ll (monoL _ e) (.inl (add_assoc ..))

theorem span_lt (z : 0 < p) : span p < step p +ₙ step p := by
  have t : 0 < ev (ev (cube p)) := tll (tll (prod_pos (prod_pos z z) z)
    (leP _ _)) (leP _ _)
  have eq : span p +ₙ ev (ev (cube p)) = step p +ₙ step p := by
    unfold span tenfold step eightfold ev
    ac_rfl
  rw [←eq]
  simpa only [p0] using strictR (span p) t

/-- At most five possible output ranks per input cell, including both
binary expansions on the boundary. -/
theorem box_near (z : 0 < p) (a : u ≤ p) (b : v ≤ p) (l : X < p)
    (d : Box p u v Y X) (e : Box p u v Z X) : Y ≤ S (S Z) := by
  have k := ll d.2 (cell_width a b l)
  have w := tll (strictR (step p *ₙ S Z) (span_lt z))
    (show step p *ₙ S Z +ₙ (step p +ₙ step p) ≤ step p *ₙ S (S (S Z)) by
      rw [times_s _ (S (S Z)),times_s _ (S Z),add_assoc];exact refl _)
  exact ltS.mp (prod_cancel_lt (llt (ll k (monoL _ e.1)) w))

theorem four_gap (z : 0 < p) :
    step p +ₙ span p < ev (ev (sixfold (cube p))) := by
  have t : 0 < ev (ev (cube p)) := tll (tll (prod_pos (prod_pos z z) z)
    (leP _ _)) (leP _ _)
  have eq : step p +ₙ span p +ₙ ev (ev (cube p)) = ev (ev (sixfold (cube p))) := by
    unfold span tenfold step eightfold sixfold ev
    ac_rfl
  rw [←eq]
  simpa only [p0] using strictR (step p +ₙ span p) t

theorem box_order (z : 0 < p) (a : u ≤ p) (b : v ≤ p) (l : Y < p)
    (d : Box p u v L X) (e : Box p u v R Y) (w : S (S (S (S X))) ≤ Y) :
    L < R := by
  let four := ev (ev (1:N M))
  have h : X +ₙ four = S (S (S (S X))) := by
    simp only [four,ev,show (1:N M) = S 0 from rfl,ps,p0]
  rw [←h] at w
  have g := (secant a b (moving p) (X:=X) (D:=four) rfl (ll w (le_of_lt l))).1
  rw [show sixfold (cube p) *ₙ four = ev (ev (sixfold (cube p))) by
    rw [show four = ev (ev 1) from rfl,even_times,even_times,times_comm _ 1,unit_times]] at g
  have x := tll (strictR (first p u v X) (four_gap z)) (ll g (first_mono a b w (le_of_lt l)))
  have m := ll d.2 (cell_width a b (tll (next X)
    (ll (by rw [h];exact le_of_lt (trans (next _) (trans (next _) (next _)))) (ll w (le_of_lt l)))))
  have j : step p *ₙ S L < step p *ₙ S R := by
    rw [times_s]
    apply llt (monoL _ m)
    have o : first p u v X +ₙ span p +ₙ step p =
        first p u v X +ₙ (step p +ₙ span p) := by ac_rfl
    rw [o]
    exact tll x e.1
  exact ss.mp (prod_cancel_lt j)
end Triangle
end MartinLR.Recovery
