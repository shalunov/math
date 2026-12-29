import RR.ModelBallEnergy
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {F C : N M → N M → Prop} {d n r k a j l m e u : N M}
variable {f x y : Fn M} {V : Real M}

/-- Exact finite correlation bound at tolerance 2^(-r). The clopen
error allowance is half the tolerance. The mass threshold is its
square, as in the printed proof. -/
theorem column_bound (g : SeqDef M F) (c : SeqDef M C) (v : Inside f) (w : Inside x)
    (z : Inside y) (b : ∀ i, y i = 0 ∨ y i = 1)
    (q : ∀ i, i < n → Close f (x i) j) (t : ∀ i, i < n → x i < d)
    (p : ∀ i w, F i w → Level d w) (s : ∀ i w, C i w → F i w)
    (err : stretch (gridSize (no F C) n) (S r) ≤ stretch n d)
    (mass : stretch (ballEnergy C f j d n) (ev (S r)) ≤ stretch (stretch n d) d) :
    stretch (gridSize (yes F (signAt x y)) n) r ≤
      plus (stretch (gridSize (no F (signAt x y)) n) r) (stretch n d) := by
  apply signed_bound g c (signD w z) p s err
  have h : amplitude C (signAt x y) = fun i => coefficient C i (x i) :=
    funext fun i => signed_coefficient C x y i (b i)
  rw [h]
  exact ll (stretch_mono _ (selected_energy c v w q t)) mass

theorem times_mono (h : a ≤ k) (u : N M) : times a u ≤ times k u := by
  obtain ⟨y,rfl⟩ := apart h
  rw [add_times]
  exact leP _ _

theorem below_ball (h : Ceiling V l j (plus (ev (S r)) k) a) (b : a < pow k)
    (y : e < l) (t : stretch m u ≤ times (charge V (cp j e) u) n) :
    stretch m (ev (S r)) ≤ n := by
  have v := ll (h e y u) (stretch_mono u (.inr b))
  rw [scaled_pow] at v
  have z := ll (stretch_mono _ t) (by
    rw [← times_scale]
    exact times_mono v n)
  rw [times_scale,times_pow,stretch_swap m,stretch_assoc m,stretch_swap n] at z
  exact cancel_stretch (cancel_stretch z)

/-- Excess correlation forces either a large clopen approximation
error or a closed-ball energy larger than every finite stage of every
listed mass row. No selection of a mesh point is made in the program. -/
theorem energy_obstruction (g : SeqDef M F) (c : SeqDef M C) (v : Inside f) (w : Inside x)
    (z : Inside y) (b : ∀ i, y i = 0 ∨ y i = 1)
    (q : ∀ i, i < n → Close f (x i) j) (t : ∀ i, i < n → x i < d)
    (p : ∀ i w, F i w → Level d w) (s : ∀ i w, C i w → F i w)
    (h : Ceiling V l j (plus (ev (S r)) k) a) (a₀ : a < pow k)
    (over : plus (stretch (gridSize (no F (signAt x y)) n) r) (stretch n d) <
      stretch (gridSize (yes F (signAt x y)) n) r) :
    stretch n d < stretch (gridSize (no F C) n) (S r) ∨
      ∀ e, e < l → ∀ u, times (charge V (cp j e) u) (stretch (stretch n d) d) <
        stretch (ballEnergy C f j d n) u := by
  rcases total (stretch (gridSize (no F C) n) (S r)) (stretch n d) with err|err
  · refine .inr (fun e l u => (total _ _).resolve_left (fun h' => ?_))
    exact nlt (column_bound g c v w z b q t p s err (below_ball h a₀ l h')) over
  exact .inl err

end RR.Internal.Rounding
