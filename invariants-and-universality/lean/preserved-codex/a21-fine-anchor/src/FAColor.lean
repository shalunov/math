import FAPackets
import FASum

/-! Cleared denominators for the span and cell-count costs. Each color
has strictly increasing column coordinates on the two physical sides. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable {m l T U n d t : ℕ} {a b : Fin n} {z z' : Bool}
    {A : Type} {f g : ℕ → A}

theorem clear_cost {L r : ℕ}
    (hs : 512*m ≤ 64 * (T/l + U/l + 2) + 3 * (r*L))
    (hc : r * (l*L) ≤ T + U + 3 * (l*L)) :
    512*m*l ≤ 67*(T+U) + 128*l + 9*(l*L) := by
  have hx := Nat.div_mul_le_self T l
  have hy := Nat.div_mul_le_self U l
  calc
    _ ≤ (64 * (T/l + U/l + 2) + 3 * (r*L)) * l := Nat.mul_le_mul_right l hs
    _ = 64*(T/l*l + U/l*l + 2*l) + 3*(r*(l*L)) := by ring
    _ ≤ _ := by omega

variable (X : Track m T) (Y : Track m U)

theorem color_bound (hl : 0 < l) (ht : 0 < t) (hne : a ≠ b)
    (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (hx : ∀ i, X.x i < d * span 8 (n*d) t * l)
    (hy : ∀ i, Y.x i < d * span 8 (n*d) t * l)
    (S : Finset (Fin m)) (he : ∀ i ∈ S, f (X.x i / l) = g (Y.x i / l))
    (paint : Fin m → Fin l) (proper : (X.grid Y hl).Proper S paint) (c : Fin l) :
    512 * (S.filter (fun i => paint i = c)).card * l ≤
      67*(T+U) + 128*l + 9*(l * span 8 (n*d) t) := by
  let B := S.filter (fun i => paint i = c)
  let r := B.orderEmbOfFin rfl
  have mem (i) : r i ∈ S ∧ paint (r i) = c := mem_filter.mp (B.orderEmbOfFin_mem rfl i)
  have ho {i j} (h : i < j) := proper _ (mem i).1 _ (mem j).1 (r.strictMono h)
    ((mem i).2.trans (mem j).2.symm)
  have hr : StrictMono (fun i => X.bin hl (r i)) := fun _ _ h => (ho h).1
  have hs : StrictMono (fun i => Y.bin hl (r i)) := fun _ _ h => (ho h).2
  let P := X.floorStream hl r hr
  let Q := Y.floorStream hl r hs
  have hp (i) : P.x i < d * span 8 (n*d) t := (Nat.div_lt_iff_lt_mul hl).mpr (hx (r i))
  have hq (i) : Q.x i < d * span 8 (n*d) t := (Nat.div_lt_iff_lt_mul hl).mpr (hy (r i))
  let G := (subtrack X r).grid (subtrack Y r) (Nat.mul_pos hl hL)
  have h := stream_bound P Q G ht hne hf hg hL hp hq (subgrid X Y hl hL r hr hs)
    (fun i => he _ (mem i).1)
  exact clear_cost h (exposure X Y hl hL r)

theorem body_bound (hl : 0 < l) (ht : 0 < t) (hne : a ≠ b)
    (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (hx : ∀ i, X.x i < d * span 8 (n*d) t * l)
    (hy : ∀ i, Y.x i < d * span 8 (n*d) t * l)
    (S : Finset (Fin m)) (he : ∀ i ∈ S, f (X.x i / l) = g (Y.x i / l)) :
    512 * S.card ≤ 67*(T+U) + 128*l + 9*(l * span 8 (n*d) t) := by
  obtain ⟨paint,proper⟩ := (X.grid Y hl).coloring hl (X.bin_capacity hl) (Y.bin_capacity hl) S
  have hh := sum_le_sum (s := univ)
    (fun c _ => color_bound X Y hl ht hne hf hg hL hx hy S he paint proper c)
  rw [← sum_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at hh
  simp only [mem_univ, filter_true] at hh
  exact Nat.le_of_mul_le_mul_right (hh.trans_eq (Nat.mul_comm l _)) hl
end ToralAbC.Symbolic.DepthOne.Fine
