import IU1077BoundedFlight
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

theorem wheel_origin {n : ℕ} : wheel w n 1 = zpowers (w^n) := by
  rw [wheel,map_one]; rfl

include h hg eq

theorem wheel_identifies {n : ℕ} (hn : n ≠ 0) {a : L.Q}
    (e : wheel w n 1 = wheel w n a) : a ∈ track w 1 := by
  have y : w^n ∈ axisGroup g := by rw [← eq]; exact pow_mem (mem_zpowers _) _
  have ne : w^n ≠ 1 := fun he => primitive_regular hg eq
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,Nat.pos_of_ne_zero hn,he⟩)
  have t : MulAut.conj a (w^n) ∈ wheel w n a := mem_zpowers _
  rw [← e,wheel_origin] at t
  have u := no_cross h hg y ne ((zpowers_le.mpr y) t)
  change (1 : L.Q)⁻¹*a ∈ zpowers w
  rw [inv_one,one_mul,eq]
  exact u

theorem off_axis : ∃ b : L.Q, b ∉ zpowers w := by
  by_contra! hall
  have nz : g ≠ 1 := fun e => hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,
    by rw [pow_one,e]⟩)
  apply h.conjugates g nz
  apply (finite_singleton g).subset
  rintro _ ⟨z,rfl⟩
  have hz := hall z
  rw [eq,axisGroup,mem_centralizer_singleton_iff] at hz
  change z*g*z⁻¹ = g
  rw [hz,mul_inv_cancel_right]

include hh line

theorem transverse :
    ∃ (t : L.Q) (M : ℕ), (metric L).span w C δ ≤ M ∧ t ∉ zpowers w ∧
      10*M < (metric L).proj w 1 1 t ∧
      ∀ a ∉ zpowers w, (metric L).proj w a 1 t ≤ M := by
  let W := metric L
  obtain ⟨b,hb⟩ := off_axis h hg eq
  let M := W.span w C δ + W.d 1 b + W.slack w C δ
  obtain ⟨j,hj⟩ := W.escapes (primitive_regular hg eq) (11*M+1)
  let s := w^j
  have hs : s ∈ zpowers w := pow_mem (mem_zpowers _) _
  have h1 : s ∈ track w 1 := by
    change (1 : L.Q)⁻¹*s ∈ zpowers w
    rwa [inv_one,one_mul]
  have move (a : L.Q) : W.proj w a s (s*b) ≤ W.d 1 b + W.slack w C δ := by
    simpa only [W.length_translate] using W.projection_bound hh line a s (s*b)
  refine ⟨s*b,M,by unfold M W; omega,?_,?_,?_⟩
  · intro z
    exact hb (by simpa only [inv_mul_cancel_left] using mul_mem (inv_mem hs) z)
  · have hd : W.proj w 1 1 s = W.d 1 s := by
      rw [proj,W.foot_base,← W.foot_same _ h1,W.foot_base]
    have r : W.proj w 1 1 s ≤ W.proj w 1 1 (s*b) + W.proj w 1 s (s*b) := by
      unfold proj; rw [W.d_symm (W.foot w 1 s) (W.foot w 1 (s*b))]
      exact W.d_triangle ..
    rw [hd] at r
    have := move 1
    change 11*M+1 ≤ W.d 1 s at hj
    change 10*M < W.proj w 1 1 (s*b)
    unfold M at *; omega
  intro a ha
  have an : (1 : L.Q) ∉ track w a := by
    intro t
    change a⁻¹*1 ∈ zpowers w at t
    rw [mul_one,inv_mem_iff] at t
    contradiction
  have z := separated_tracks h hg eq hh line an (based_track ..) h1
  refine (W.d_triangle _ (W.foot w a s) _).trans (Nat.add_le_add z (move a) |>.trans ?_)
  unfold M W span
  omega

end
end IU1077.Cap.Filling
