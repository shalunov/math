import IU1077SeedProtected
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

theorem track_offset {x a b : L.Q} (ne : b ∉ track w a)
    {B : ℕ} (near : (metric L).d x ((metric L).foot w b x) ≤
      (metric L).d x ((metric L).foot w a x) + B) :
    (metric L).proj w a x b ≤ B + 2*(metric L).span w C δ := by
  let z := (metric L).foot w b x
  have m := separated_tracks h hg eq hh line ne ((metric L).foot_on w b x).1 (based_track w b)
  have t : (metric L).proj w a x b ≤ (metric L).proj w a x z + (metric L).proj w a z b :=
    (metric L).d_triangle ..
  change (metric L).proj w a z b ≤ _ at m
  change (metric L).d x z ≤ _ at near
  by_cases l : (metric L).slack w C δ < (metric L).proj w a x z
  · have := (metric L).projecting hh line l
    unfold span
    omega
  unfold span
  omega

/-- Two tracks with large projection on one segment and comparable
distances to its final endpoint must coincide. -/
theorem equal_tracks {x y a b : L.Q} {B : ℕ}
    (p : B + 3*(metric L).span w C δ < (metric L).proj w a x y)
    (q : B + 3*(metric L).span w C δ < (metric L).proj w b x y)
    (m : (metric L).d y ((metric L).foot w a y) ≤ (metric L).d y ((metric L).foot w b y) + B)
    (n : (metric L).d y ((metric L).foot w b y) ≤ (metric L).d y ((metric L).foot w a y) + B) :
    b ∈ track w a := by
  by_contra ne
  have nb : a ∉ track w b := fun he => ne ((track_move w _ _ he) ▸ based_track w b)
  have u := track_offset h hg eq hh line ne n
  have v := track_offset h hg eq hh line nb m
  have t : (metric L).proj w a x y ≤ (metric L).proj w a x b + (metric L).proj w a y b :=
    (metric L).d_triangle _ _ _ |>.trans (Nat.add_le_add_left ((metric L).d_symm _ _).le _)
  have s : (metric L).proj w b x y ≤ (metric L).proj w b x a + (metric L).proj w b y a :=
    (metric L).d_triangle _ _ _ |>.trans (Nat.add_le_add_left ((metric L).d_symm _ _).le _)
  have := behrstock h hg eq hh line ne x (by omega)
  omega

end
end IU1077.Cap.Filling
