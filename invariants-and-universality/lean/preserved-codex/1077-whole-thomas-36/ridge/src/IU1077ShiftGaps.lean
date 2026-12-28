import IU1077TrimSides
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] {W : Alphabet G} {V : Alphabet D}
  {f : G →* D} {w : G} {C δ : ℕ}

variable {a b c d e l t p : G} {K : ℕ}

variable (pr : W.Projects V f)
  (h : W.Detour V f w C δ K p a b c d e l t)
  (min : W.Shortest V f w C δ K p (W.d a b + W.d c d + W.d e l) (W.d a t))

include h min

theorem no_gap_shift {s : G} (hs : s ∈ f.ker) (red : W.d (s*a) t < W.d a t) :
    ¬ W.Bridge w C δ b (s⁻¹*c) ∧ ¬ W.Bridge w C δ d (s⁻¹*e) ∧
      ¬ W.Bridge w C δ l (s⁻¹*t) := by
  rw [← W.d_left s⁻¹ (s*a) t,inv_mul_cancel_left] at red
  have k := f.ker.inv_mem hs
  have eq : f (s⁻¹*t) = f a := by rw [map_mul,MonoidHom.mem_ker.mp k,one_mul,h.close]
  refine ⟨?_,?_,?_⟩
  · intro g
    exact red.not_ge ((min a b (s⁻¹*c) (s⁻¹*d) (s⁻¹*e) (s⁻¹*l) (s⁻¹*t) ⟨h.mark,h.opt,g,
      remote_shift h.cd k,W.bridge_shift h.de _,remote_shift h.el k,W.bridge_shift h.lt _,eq⟩).2
      (by rw [W.d_left,W.d_left]))
  · intro g
    exact red.not_ge ((min a b c d (s⁻¹*e) (s⁻¹*l) (s⁻¹*t) ⟨h.mark,h.opt,h.bc,h.cd,g,
      remote_shift h.el k,W.bridge_shift h.lt _,eq⟩).2 (by rw [W.d_left]))
  intro g
  exact red.not_ge ((min a b c d e l (s⁻¹*t) ⟨h.mark,h.opt,h.bc,h.cd,h.de,h.el,g,eq⟩).2 rfl)

end
end IU1077.Alphabet
