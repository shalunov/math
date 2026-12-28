import IU1077LeastCoset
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

theorem close_base {a x z : L.Q}
    (gate : (metric L).proj w z x z ≤ (metric L).slack w C δ)
    (big : (metric L).span w C δ < (metric L).proj w a x z) :
    (metric L).d z ((metric L).foot w z a) ≤ 2 * (metric L).span w C δ := by
  have ne : z ∉ track w a := by
    intro he
    unfold proj at gate
    rw [(metric L).foot_same w he,(metric L).foot_same w he] at gate
    unfold span proj at big
    omega
  have t := behrstock h hg eq hh line ne x big
  have u := (metric L).d_triangle z ((metric L).foot w z x) ((metric L).foot w z a)
  unfold proj at gate t
  rw [(metric L).foot_base,(metric L).d_symm] at gate
  unfold span at *
  omega

/-- Two separated feet of minimizing sides on one track cannot
both be seen at large projection from the same auxiliary track. -/
theorem separate_sides {a x y u v : L.Q} (hv : v ∈ track w u)
    (far : 4 * (metric L).span w C δ < (metric L).d u v)
    (m : (metric L).proj w u x u ≤ (metric L).slack w C δ)
    (n : (metric L).proj w v y v ≤ (metric L).slack w C δ) :
    (metric L).proj w a x u ≤ (metric L).span w C δ ∨
    (metric L).proj w a y v ≤ (metric L).span w C δ := by
  by_contra! big
  have c := close_base h hg eq hh line m big.1
  have d := close_base h hg eq hh line n big.2
  rw [(metric L).foot_same w hv,(metric L).d_symm] at d
  have := (metric L).d_triangle u ((metric L).foot w u a) v
  omega

end
end IU1077.Cap.Filling
