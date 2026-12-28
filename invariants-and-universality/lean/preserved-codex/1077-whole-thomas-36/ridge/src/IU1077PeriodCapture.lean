import IU1077PeriodShortcut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
  (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

def cutoff (W : Alphabet L.Q) (w : L.Q) (C δ : ℕ) := 100*(W.span w C δ + δ + 1)

include h hg eq hh line

theorem capture {x a : L.Q} {i : ℕ}
    (big : cutoff (metric L) w C δ < (metric L).proj w a 1 (x^i))
    (outside : x*a ∉ track w a) :
    let W := metric L
    W.proj w a 1 (x^i) ≤ W.d 1 x + 3*W.span w C δ + 2*δ := by
  let W := metric L
  let p := W.foot w a 1
  let q := W.foot w a (x^i)
  have span : W.slack w C δ ≤ W.span w C δ := by unfold Alphabet.span; omega
  change 100*(W.span w C δ+δ+1) < W.proj w a 1 (x^i) at big
  have long := W.long_track hh line (a := a) (x := 1) (y := x^i) (by omega)
  have pp : p ∈ track w a := (W.foot_on w a _).1
  have qq : q ∈ track w a := (W.foot_on w a _).1
  obtain ⟨u,v⟩ := W.displace_pair hh ((Commute.refl x).pow_right i) long
  have bound := separated_tracks h hg eq hh line outside ((track_shift w a x _).mpr pp)
    ((track_shift w a x _).mpr qq)
  have t : W.proj w a (x*p) (x*q) ≤ W.span w C δ :=
    bound.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have k := W.gates_compare hh line pp qq u v (W.d_left x p q).symm
  change W.d p q ≤ W.d 1 x + 3*W.span w C δ + 2*δ
  unfold p q at t k ⊢
  omega

/-- Any sufficiently long rotation overlap along a shortest conjugate
of a quotient-periodic element must be on an axis it stabilizes. -/
theorem fixes_track {x a r : L.Q} {n i : ℕ}
    (best : ∀ u, (metric L).d 1 x ≤ (metric L).d u (x*u))
    (best' : ∀ u, (metric L).d 1 x ≤ (metric L).d (r*u) (x*u))
    (hr : r ∈ wheel w n a)
    (big : cutoff (metric L) w C δ < (metric L).proj w a 1 (x^i))
    (small : (metric L).proj w a r (x^i) ≤ 24*(metric L).span w C δ) :
    x*a ∈ track w a := by
  by_contra out
  have lim := capture h hg eq hh line big out
  let W := metric L
  change W.proj w a 1 (x^i) ≤ W.d 1 x + 3*W.span w C δ + 2*δ at lim
  change 100*(W.span w C δ+δ+1) < W.proj w a 1 (x^i) at big
  have span : W.slack w C δ ≤ W.span w C δ := by unfold Alphabet.span; omega
  have long := W.long_track hh line (a := a) (x := 1) (y := x^i) (by omega)
  have foot : W.foot w a r = r * W.foot w a 1 := by
    simpa only [mul_one] using W.wheel_shift w n hr 1
  change W.d (W.foot w a r) (W.foot w a (x^i)) ≤ 24*W.span w C δ at small
  rw [foot] at small
  unfold proj at big lim
  exact (W.shortcut hh long best small (by omega) (by omega) (by omega)).not_ge (best' _)

end
end IU1077.Cap.Filling
