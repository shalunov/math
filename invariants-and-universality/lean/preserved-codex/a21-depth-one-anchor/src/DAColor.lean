import DACoarse
import DAFlip

/-! Lift the coarse rate to arbitrarily displaced physical positions.
Colors are assigned by the checked grid algorithm at true floor indices. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

variable {k s D K T U L : ℕ} {a b : Fin K}

def signRead (s D L : ℕ) (a : Fin K) (z : Bool) (x : ℕ) :=
  raw s 1 D a (orient z (D * span s (K*D) 1) (x/L))

variable (X : Track k T) (Y : Track k U)

theorem one_color (hs : 8 ≤ s) (hne : a ≠ b) (z : Bool)
    (hB : 0 < span s (K*D) 1) (hL : 0 < L)
    (hx : ∀ i, X.x i < D * span s (K*D) 1 * L)
    (hy : ∀ i, Y.x i < D * span s (K*D) 1 * L)
    (S : Finset (Fin k))
    (he : ∀ i ∈ S, signRead s D L a z (X.x i) = signRead s D L b z (Y.x i))
    (f : Fin k → Fin L) (hf : (X.grid Y hL).Proper S f) (c : Fin L) :
    s * (S.filter (fun i => f i = c)).card ≤
      2 * (T/L+2 + (U/L+2)) + 3 * span s (K*D) 1 := by
  let A := S.filter (fun i => f i = c)
  let r := A.orderEmbOfFin rfl
  have mem (i) : r i ∈ S ∧ f (r i) = c := mem_filter.mp (A.orderEmbOfFin_mem rfl i)
  have ho {i j} (h : i < j) := hf _ (mem i).1 _ (mem j).1 (r.strictMono h)
    ((mem i).2.trans (mem j).2.symm)
  let P := X.floorStream hL r (fun _ _ h => (ho h).1)
  let Q := Y.floorStream hL r (fun _ _ h => (ho h).2)
  have hp (i) : P.x i < D * span s (K*D) 1 := (Nat.div_lt_iff_lt_mul hL).mpr (hx (r i))
  have hq (i) : Q.x i < D * span s (K*D) 1 := (Nat.div_lt_iff_lt_mul hL).mpr (hy (r i))
  apply coarse_rate (P.turned z hp) (Q.turned z hq) hs hne hB
    (P.turned_lt z hp) (Q.turned_lt z hq)
  intro i
  exact he (r (order z i)) (mem _).1

theorem colored_rate (hs : 8 ≤ s) (hne : a ≠ b) (z : Bool)
    (hB : 0 < span s (K*D) 1) (hL : 0 < L)
    (hx : ∀ i, X.x i < D * span s (K*D) 1 * L)
    (hy : ∀ i, Y.x i < D * span s (K*D) 1 * L)
    (S : Finset (Fin k))
    (he : ∀ i ∈ S, signRead s D L a z (X.x i) = signRead s D L b z (Y.x i)) :
    s * S.card ≤ 2 * (T+U) + (8 + 3 * span s (K*D) 1) * L := by
  obtain ⟨f, hf⟩ := (X.grid Y hL).coloring hL (X.bin_capacity hL) (Y.bin_capacity hL) S
  have hh := sum_le_sum (s := univ)
    (fun c _ => one_color X Y hs hne z hB hL hx hy S he f hf c)
  rw [← mul_sum, sum_card_fiberwise_eq_card_filter, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at hh
  simp only [mem_univ, filter_true] at hh
  refine hh.trans ?_
  calc
    _ = 2 * (T/L*L + U/L*L) + (8 + 3 * span s (K*D) 1) * L := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add
      (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _))) _
end ToralAbC.Symbolic.DepthOne
