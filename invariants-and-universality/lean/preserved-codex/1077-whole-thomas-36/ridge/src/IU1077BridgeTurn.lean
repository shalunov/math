import IU1077TrackCuts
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

include h hg eq hh line
theorem rotate_bridge {a x y : L.Q} (b : (metric L).Bridge w C δ x y)
    (big : 7*(metric L).span w C δ < (metric L).proj w a x y)
    {n : ℕ} {s : L.Q} (hs : s ∈ wheel w n a) :
    (metric L).Bridge w C δ x (s*y) := by
  obtain ⟨z,⟨p,hp,lp⟩,q,hq,lq⟩ := b
  have same : z ∈ track w a := by
    by_contra ne
    have u := separated_tracks h hg eq hh line ne hp hq
    have v := (metric L).projection_bound hh line a x p
    have t := (metric L).projection_bound hh line a q y
    rw [(metric L).d_symm q y] at t
    have r : (metric L).proj w a x y ≤
        (metric L).proj w a x p + (metric L).proj w a p y := (metric L).d_triangle ..
    have r' : (metric L).proj w a p y ≤
        (metric L).proj w a p q + (metric L).proj w a q y := (metric L).d_triangle ..
    unfold span at *
    omega
  have k := (metric L).close_shift (w := w) (C := C) (δ := δ) (a := z)
    (x := y) ⟨q,hq,lq⟩ s
  have wh : s ∈ wheel w n z := (wheel_same w n same) ▸ hs
  unfold CloseTo at k
  rw [track_move w z _ (wheel_track w n wh)] at k
  exact ⟨z,⟨p,hp,lp⟩,k⟩

end
end IU1077.Cap.Filling
