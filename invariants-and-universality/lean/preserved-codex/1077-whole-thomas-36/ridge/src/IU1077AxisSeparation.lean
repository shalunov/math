import IU1077TrackBounds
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

theorem separated_tracks {a b x y : L.Q} (ne : b ∉ track w a)
    (hx : x ∈ track w b) (hy : y ∈ track w b) :
    (metric L).proj w a x y ≤ (metric L).reach w C δ ((metric L).d 1 w) := by
  by_contra! big
  obtain ⟨z,hz,nz,t⟩ := (metric L).shared_power hh line hx hy big
  rw [eq] at hz
  have hm : MulAut.conj (a⁻¹*b) w ∈ axisGroup z :=
    mem_centralizer_singleton_iff.mpr t.symm
  rw [equal_axis h hg hz nz] at hm
  have mw : w ∈ axisGroup g := eq ▸ mem_zpowers w
  have nw : w ≠ 1 := fun we => primitive_regular hg eq
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by rw [pow_one,we]⟩)
  apply ne
  change a⁻¹*b ∈ zpowers w
  rw [eq]
  exact no_cross h hg mw nw hm

theorem closer_track {a b x : L.Q} (ne : b ∉ track w a)
    (big : (metric L).span w C δ < (metric L).proj w a x b) :
    (metric L).d x ((metric L).foot w a x) < (metric L).d x ((metric L).foot w b x) := by
  let W := metric L
  let y := W.foot w b x
  have t := separated_tracks h hg eq hh line ne (W.foot_on w b x).1 (based_track w b)
  have u : W.proj w a x b ≤ W.proj w a x y + W.proj w a y b := W.d_triangle _ _ _
  change W.proj w a y b ≤ W.reach w C δ (W.d 1 w) at t
  change W.reach w C δ (W.d 1 w) + W.slack w C δ + 1 < W.proj w a x b at big
  have l : W.slack w C δ < W.proj w a x y := by omega
  have k := W.projecting hh line l
  change W.d x (W.foot w a x) < W.d x y
  omega

theorem behrstock {a b : L.Q} (ne : b ∉ track w a) (x : L.Q)
    (big : (metric L).span w C δ < (metric L).proj w a x b) :
    (metric L).proj w b x a ≤ (metric L).span w C δ := by
  have nt : a ∉ track w b := fun e => ne ((track_move w _ _ e) ▸ based_track w b)
  exact le_of_not_gt (fun e => (closer_track h hg eq hh line ne big).asymm
    (closer_track h hg eq hh line nt e))

end
end IU1077.Cap.Filling
