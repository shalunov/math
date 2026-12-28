import IU1077RailPolygon
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet
variable {E : Type} [Group E] {f : G →* E} {V : Alphabet E}
  (pr : W.Projects V f) (ft : f t = 1) (hm : 0 < m)
variable {a b c d e l last p : G} {K : ℕ}

variable (h : A.Detour V f K p a b c d e l last)
  (min : A.Shortest V f K p (W.d a b + W.d c d + W.d e l) (W.d a last))

include h min

theorem no_gap_shift {s : G} (hs : s ∈ f.ker) (red : W.d (s*a) last < W.d a last) :
    ¬ A.spanGap b (s⁻¹*c) ∧ ¬ A.spanGap d (s⁻¹*e) ∧
      ¬ A.spanGap l (s⁻¹*last) := by
  rw [← W.d_left s⁻¹ (s*a) last,inv_mul_cancel_left] at red
  have k := f.ker.inv_mem hs
  have eq : f (s⁻¹*last) = f a := by rw [map_mul,MonoidHom.mem_ker.mp k,one_mul,h.close]
  refine ⟨?_,?_,?_⟩
  · intro g
    exact red.not_ge ((min a b (s⁻¹*c) (s⁻¹*d) (s⁻¹*e) (s⁻¹*l) (s⁻¹*last) ⟨h.mark,h.opt,g,
      remote_shift h.cd k,A.shift_gap h.de _,remote_shift h.el k,A.shift_gap h.lt _,eq⟩).2
      (by rw [W.d_left,W.d_left]))
  · intro g
    exact red.not_ge ((min a b c d (s⁻¹*e) (s⁻¹*l) (s⁻¹*last) ⟨h.mark,h.opt,h.bc,h.cd,g,
      remote_shift h.el k,A.shift_gap h.lt _,eq⟩).2 (by rw [W.d_left]))
  intro g
  exact red.not_ge ((min a b c d e l (s⁻¹*last) ⟨h.mark,h.opt,h.bc,h.cd,h.de,h.el,g,eq⟩).2 rfl)

end
end IU1077.Spin.Marking
