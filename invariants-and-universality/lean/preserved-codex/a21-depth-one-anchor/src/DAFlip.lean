import DATrack

/-! A common flip reverses both the stream and the ambient positions.
The reflected support lies in the reflected crop. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

variable {k N T W : ℕ}

def orient (b : Bool) (N x : ℕ) := if b then N - (x + 1) else x

theorem orient_lt (b : Bool) {x : ℕ} (h : x < N) : orient b N x < N := by
  unfold orient; split <;> omega

theorem reflect_floor (hW : 0 < W) (b : Bool) {x : ℕ} (hx : x < N*W) :
    orient b (N*W) x / W = orient b N (x/W) := by
  cases b
  · rfl
  change (N*W - (x+1))/W = N - (x/W+1)
  have ha := (Nat.div_lt_iff_lt_mul hW).mpr hx
  have hb := floor_bounds hW x
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, Nat.succ_mul]
    omega
  · rw [Nat.succ_mul, Nat.sub_mul, Nat.succ_mul]
    omega

theorem order_floor (b : Bool) (hW : 0 < W) (i : Fin (N*W)) :
    (order b i).val / W = orient b N (i.val / W) := by
  have eq : (order b i).val = orient b (N*W) i.val := by
    cases b <;> rfl
  rw [eq, reflect_floor hW b i.isLt]

namespace Track
variable (X : Track k T)

def turned (b : Bool) (h : ∀ i, X.x i < N) : Track k T where
  x i := orient b N (X.x (order b i))
  inc := by
    intro i j hij
    cases b
    · exact X.inc hij
    · change N - (X.x i.rev + 1) < N - (X.x j.rev + 1)
      have := X.inc (Fin.rev_lt_rev.mpr hij)
      have := h i.rev
      omega
  base := if b then N - (X.base + T) else X.base
  lo := by
    intro i
    cases b
    · exact X.lo i
    · change N - (X.base + T) ≤ N - (X.x i.rev + 1)
      have := X.hi i.rev
      omega
  hi := by
    intro i
    cases b
    · exact X.hi i
    · change N - (X.x i.rev + 1) < N - (X.base + T) + T
      have := X.lo i.rev
      have := X.hi i.rev
      have := h i.rev
      omega

theorem turned_lt (b : Bool) (h : ∀ i, X.x i < N) (i) :
    (X.turned b h).x i < N := orient_lt b (h _)

end Track
end ToralAbC.Symbolic.DepthOne
