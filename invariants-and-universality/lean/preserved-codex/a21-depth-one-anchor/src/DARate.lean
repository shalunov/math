import DATrack

/-! Rate inside one visited pair of stripes. The local pattern indices
are absolute coarse positions reduced modulo the actual stripe span. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

variable {k s D K T U N : ℕ}

def extend (x : Fin k → ℕ) (i : ℕ) : ℕ := if h : i < k then x ⟨i,h⟩ else 0

theorem extend_at (x : Fin k → ℕ) (i : ℕ) (hi : i < k) : extend x i = x ⟨i,hi⟩ :=
  dite_eq_left hi

theorem finite_rate (hs : 8 ≤ s) (r t : Fin N) (hne : r ≠ t)
    (x y : Fin k → ℕ) (hk : 0 < k) (hx : StrictMono x) (hy : StrictMono y)
    (he : ∀ i, letter s (run s 1 r.val) (x i) = letter s (run s 1 t.val) (y i)) :
    ∃ i j, s*k + x i + y i ≤ x j + y j + span s N 1 := by
  have inc (z : Fin k → ℕ) (hz : StrictMono z) (i : ℕ) (hi : i < k - 1) :
      extend z i < extend z (i+1) := by
    rw [extend_at z i (by omega), extend_at z (i+1) (by omega)]
    exact hz (Fin.lt_def.mpr (Nat.lt_succ_self i))
  have eq (i : ℕ) (hi : i ≤ k - 1) :
      letter s (run s 1 r.val) (extend x i) = letter s (run s 1 t.val) (extend y i) := by
    rw [extend_at x i (by omega), extend_at y i (by omega)]
    exact he _
  have h := Nested.Slide.rate hs (by decide : 0 < 1) r t hne _ _ _ (inc x hx) (inc y hy) eq
  rw [Nat.sub_add_cancel hk, extend_at x 0 hk, extend_at y 0 hk,
    extend_at x (k-1) (by omega), extend_at y (k-1) (by omega)] at h
  exact ⟨_, _, h⟩

namespace Track
variable (X : Track k T) {B : ℕ}

theorem stripe (hB : 0 < B) (hd : ∀ i, X.x i < D * B)
    (e : Fin N → Fin k) (he : StrictMono e) (hn : 0 < N)
    (h : ∀ i j, X.bin hB (e i) = X.bin hB (e j)) :
    ∃ d : Fin D, StrictMono (fun i => X.x (e i) % B) ∧
      ∀ i, B*d.val + X.x (e i) % B = X.x (e i) := by
  let d : Fin D := ⟨X.x (e ⟨0,hn⟩) / B, (Nat.div_lt_iff_lt_mul hB).mpr (hd _)⟩
  have heq (i) : X.x (e i) / B = d.val := by
    change _ = X.x (e ⟨0,hn⟩) / B
    rw [← X.unbin hB, ← X.unbin hB (e ⟨0,hn⟩), h i ⟨0,hn⟩]
  have add (i) : B*d.val + X.x (e i) % B = X.x (e i) := by
    rw [← heq i, Nat.div_add_mod]
  refine ⟨d, ?_, add⟩
  intro i j hij
  dsimp only
  have := X.inc (he hij)
  have := add i
  have := add j
  omega

theorem span_dif {m n : ℕ} (G : Replacement.Grid k m n)
    (c : G.Used) {i j : Fin k} (hi : i ∈ G.group c) (hj : j ∈ G.group c) :
    X.x j ≤ X.x i + G.width X.localIndex c := by
  have a := G.inside X.localIndex c hi
  have b := G.inside X.localIndex c hj
  have hc := G.span_ends X.localIndex c
  rw [X.local_val] at a b
  have := X.lo i
  have := X.lo j
  omega

end Track
end ToralAbC.Symbolic.DepthOne
