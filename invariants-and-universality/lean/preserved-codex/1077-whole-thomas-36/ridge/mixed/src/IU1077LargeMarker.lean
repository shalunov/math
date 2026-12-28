import IU1077PowerWindow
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

theorem marker_word {b : L.Q} (hb : b ∉ axisGroup g)
    {M : ℕ} (big : (metric L).span w C δ + (metric L).d 1 b +
      (metric L).slack w C δ + (metric L).d 1 g + 1 ≤ M)
    (l : ℕ) :
    ∃ j : ℕ, let t := g^j*b
      t ∉ zpowers w ∧ l < (metric L).proj w 1 1 t ∧
      (metric L).proj w 1 1 t ≤ l+4*M ∧ (metric L).d 1 t ≤ l+4*M ∧
      ∀ a ∉ zpowers w, (metric L).proj w a 1 t ≤ M := by
  let W := metric L
  obtain ⟨j,lo,hi⟩ := W.sample_length hg (l+2*M)
  let s := g^j
  have hs : s ∈ zpowers w := by rw [eq]; exact pow_mem (along g).property _
  have h1 : s ∈ track w 1 := by
    change (1 : L.Q)⁻¹*s ∈ zpowers w
    rwa [inv_one,one_mul]
  have move (a : L.Q) : W.proj w a s (s*b) ≤ W.d 1 b + W.slack w C δ := by
    simpa only [W.length_translate] using W.projection_bound hh line a s (s*b)
  have hd : W.proj w 1 1 s = W.d 1 s := by
    rw [proj,W.foot_base,← W.foot_same _ h1,W.foot_base]
  change W.span w C δ + W.d 1 b + W.slack w C δ + W.d 1 g + 1 ≤ M at big
  change l+2*M ≤ W.d 1 s at lo
  change W.d 1 s ≤ l+2*M+W.d 1 g at hi
  have z := move 1
  refine ⟨j,?_,?_,?_,?_,?_⟩
  · intro k
    change s*b ∈ zpowers w at k
    apply hb
    rw [← eq]
    simpa only [inv_mul_cancel_left] using mul_mem (inv_mem hs) k
  · have r : W.proj w 1 1 s ≤ W.proj w 1 1 (s*b) + W.proj w 1 s (s*b) := by
      unfold proj; rw [W.d_symm (W.foot w 1 s) (W.foot w 1 (s*b))]
      exact W.d_triangle ..
    change l < W.proj w 1 1 (s*b)
    omega
  · have r : W.proj w 1 1 (s*b) ≤ W.proj w 1 1 s + W.proj w 1 s (s*b) := W.d_triangle ..
    change W.proj w 1 1 (s*b) ≤ _
    omega
  · have := W.length_mul s b
    change W.d 1 (s*b) ≤ _
    omega
  intro a ha
  have an : (1 : L.Q) ∉ track w a := by
    intro t
    change a⁻¹*1 ∈ zpowers w at t
    rw [mul_one,inv_mem_iff] at t
    contradiction
  have z' := separated_tracks h hg eq hh line an (based_track ..) h1
  refine (W.d_triangle _ (W.foot w a s) _).trans (Nat.add_le_add z' (move a) |>.trans ?_)
  unfold span at big
  unfold W at *
  omega

end
end IU1077.Cap.Filling
