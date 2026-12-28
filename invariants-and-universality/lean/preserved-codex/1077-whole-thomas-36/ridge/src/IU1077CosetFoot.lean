import IU1077SpinKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) (w : G)

def track (a : G) : Set G := {z | a⁻¹*z ∈ zpowers w}

theorem based_track (a) : a ∈ track w a := by
  change a⁻¹*a ∈ zpowers w
  rw [inv_mul_cancel]; exact one_mem _

theorem track_shift (a g z : G) : g*z ∈ track w (g*a) ↔ z ∈ track w a := by
  simp only [track,mem_ofPred_eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem track_move (a b : G) (h : b ∈ track w a) : track w b = track w a := by
  change a⁻¹*b ∈ zpowers w at h
  ext z
  change b⁻¹*z ∈ zpowers w ↔ a⁻¹*z ∈ zpowers w
  constructor
  · intro t
    simpa only [mul_assoc,mul_inv_cancel_left] using mul_mem h t
  intro t
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using mul_mem (inv_mem h) t

def least (S : Set G) (h : S.Nonempty) : G := (W.has_closest 1 h).choose

def foot (a x : G) := x * W.least (track w (x⁻¹*a)) ⟨_,based_track w _⟩

theorem foot_left (g a x : G) : W.foot w (g*a) (g*x) = g * W.foot w a x := by
  simp only [foot,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem foot_same {a b : G} (h : b ∈ track w a) (x) : W.foot w b x = W.foot w a x := by
  have t := track_move w _ _ ((track_shift w a x⁻¹ b).mpr h)
  unfold foot
  congr 2

theorem foot_on (a x) : W.Closest (track w a) x (W.foot w a x) := by
  have h := (W.has_closest 1 (show (track w (x⁻¹*a)).Nonempty from ⟨_,based_track w _⟩)).choose_spec
  have hx : W.Closest (track w (x⁻¹*a)) 1 (W.least (track w (x⁻¹*a)) ⟨_,based_track w _⟩) := h
  constructor
  · have := (track_shift w _ x _).mpr hx.1
    rwa [mul_inv_cancel_left] at this
  intro z hz
  have t := hx.2 _ ((track_shift w a x⁻¹ z).mpr hz)
  rw [← W.d_left x 1 (x⁻¹*z),mul_inv_cancel_left,mul_one] at t
  rw [foot,W.length_translate]
  exact t

theorem foot_base (a) : W.foot w a a = a := by
  have t := (W.foot_on w a a).2 _ (based_track w _)
  exact (W.d_zero.mp (Nat.eq_zero_of_le_zero (t.trans (W.d_zero.mpr rfl).le))).symm

def proj (a x y) := W.d (W.foot w a x) (W.foot w a y)

theorem proj_left (g a x y) : W.proj w (g*a) (g*x) (g*y) = W.proj w a x y := by
  rw [proj,W.foot_left,W.foot_left,W.d_left]; rfl

end
end IU1077.Alphabet
