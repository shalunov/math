import IU1077SpinPrimitive
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def Unrooted {G : Type} [Group G] (x : G) := ¬ IsOfFinOrder x ∧ zpowers x = axisGroup x

include h
theorem primitive_shift {a b : L.Q} (inf : ¬ IsOfFinOrder a) (out : b ∉ axisGroup a) (R : ℕ) :
    ∃ n : ℕ, Unrooted (a^n*b) ∧ R < (metric L).d 1 (a^n*b) := by
  obtain ⟨w,e,r,_⟩ := primitive h inf
  obtain ⟨δ,hh⟩ := h.hyperbolic
  let W := metric L
  obtain ⟨C,line⟩ := W.linear_axis hh r
  let M := W.span w C δ + W.d 1 b + W.slack w C δ + R
  obtain ⟨j,hj⟩ := W.escapes inf (11*M+1)
  let s := a^j
  have hs : s ∈ zpowers w := by rw [e]; exact pow_mem (along a).property _
  have h1 : s ∈ track w 1 := by
    change (1 : L.Q)⁻¹*s ∈ zpowers w
    rwa [inv_one,one_mul]
  have move (x : L.Q) : W.proj w x s (s*b) ≤ W.d 1 b + W.slack w C δ := by
    simpa only [W.length_translate] using W.projection_bound hh line x s (s*b)
  change 11*M+1 ≤ W.d 1 s at hj
  refine ⟨j,?_,?_⟩
  swap
  · have v := W.d_triangle 1 (s*b) s
    rw [W.d_symm (s*b) s,W.length_translate] at v
    change R < W.d 1 (s*b)
    unfold M at hj
    omega
  apply jump_primitive h inf e hh line (M := M) (by unfold M W; omega)
  · intro k
    change s*b ∈ zpowers w at k
    apply out
    rw [← e]
    simpa only [inv_mul_cancel_left] using mul_mem (inv_mem hs) k
  · have hd : W.proj w 1 1 s = W.d 1 s := by
      rw [proj,W.foot_base,← W.foot_same _ h1,W.foot_base]
    have p : W.proj w 1 1 s ≤ W.proj w 1 1 (s*b) + W.proj w 1 s (s*b) := by
      unfold proj; rw [W.d_symm (W.foot w 1 s) (W.foot w 1 (s*b))]
      exact W.d_triangle ..
    rw [hd] at p
    have := move 1
    change 10*M < W.proj w 1 1 (s*b)
    unfold M at *; omega
  intro z hz
  have an : (1 : L.Q) ∉ track w z := by
    intro t
    change z⁻¹*1 ∈ zpowers w at t
    rw [mul_one,inv_mem_iff] at t
    contradiction
  have q := separated_tracks h inf e hh line an (based_track ..) h1
  refine (W.d_triangle _ (W.foot w z s) _).trans (Nat.add_le_add q (move z) |>.trans ?_)
  unfold M W span
  omega

theorem primitive_coset {H : Subgroup L.Q} (inf : Infinite H)
    (nc : ¬ IsCyclic H) (x : L.Q) (R : ℕ) :
    ∃ u ∈ H, Unrooted (u*x) ∧ R < (metric L).d 1 (u*x) := by
  obtain ⟨δ,hh⟩ := h.hyperbolic
  obtain ⟨a,ha,t⟩ := (metric L).infinite_member hh inf
  have ex : ∃ b ∈ H, b*x ∉ axisGroup a := by
    by_contra! bad
    have y := bad 1 (one_mem _)
    rw [one_mul] at y
    have := axis_cyclic h t
    apply nc
    apply Subgroup.isCyclic_of_le (H' := axisGroup a)
    intro b hb
    simpa only [mul_inv_cancel_right] using mul_mem (bad b hb) (inv_mem y)
  obtain ⟨b,hb,q⟩ := ex
  obtain ⟨n,m⟩ := primitive_shift h t q R
  exact ⟨a^n*b,mul_mem (pow_mem ha _) hb,by rw [mul_assoc]; exact m⟩

end
end IU1077.Cap.Filling
