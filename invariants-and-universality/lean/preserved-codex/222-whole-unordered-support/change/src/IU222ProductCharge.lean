import IU222ProductGrid
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {b : N M}

theorem times_eight (a : N M) : weighted (eight M) a = twice (twice (twice a)) := by
  rw [eight,four,twice_mul,twice_mul,twice_mul,one_mul]

theorem squared_posterior (q t α β : N M) (v : 0 < b) (l : q ≤ b) (u : b ≤ twice α)
    (h : gap (weighted q β) (weighted α t) ≤ weighted (three M) b) :
    weighted (square (gap q t)) b ≤ weighted (eight M)
      (plus (weighted q (square (gap α β))) (weighted (square (three M)) b)) := by
  have z := posterior_gap q t α β u h
  have l₀ : square (weighted (gap q t) b) ≤ square (twice (plus (weighted q (gap α β)) (weighted (three M) b))) := rectangle z z
  rw [square_twice] at l₀
  have e := ll l₀ (twice_le (twice_le (square_sum _ _)))
  rw [square_mul,square_mul,square_mul,← times_eight] at e
  apply cancel_right v
  rw [wt_assoc (square _),wt_assoc (eight M),wt_left_add,wt_assoc (square (three M))]
  apply ll e
  apply wt_monoR
  apply sum_mono _ (refl _)
  rw [wt_swap q _ b]
  exact wt_monoL _ (wt_monoR _ l)

def roundLoss (M : Model.{u}) := plus (S 1) (square (three M))

theorem charged_change (q t α β predSum : N M) (v : 0 < b) (l : q ≤ b) (u : b ≤ twice α)
    (h : gap (weighted q β) (weighted α t) ≤ weighted (three M) b)
    (g : weighted q (square (gap α β)) ≤ plus predSum (weighted (S 1) (square b))) :
    weighted (square (gap q t)) b ≤
      plus (weighted (eight M) predSum) (weighted (weighted (eight M) (roundLoss M)) (square b)) := by
  apply ll (squared_posterior q t α β v l u h)
  rw [wt_assoc (eight M),← wt_add,roundLoss,wt_left_add,← add_assoc]
  apply wt_monoR
  have z := wt_monoR b (Sle.mpr v)
  rw [weighted_s,weighted_zero,zp] at z
  exact sum_mono g (wt_monoR _ z)

end IU222FO.Decode
