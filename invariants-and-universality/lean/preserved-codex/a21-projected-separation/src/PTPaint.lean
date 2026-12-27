import PTCell

/-! Color lifted columns of the unequal-rank subset, using the original
finite coloring. No coordinates are wrapped before proving strict increase. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable {m p q T U n d t : ℕ} {a b : Fin n} {z z' : Bool}
    {A : Type} {f g : ℕ → A}
variable {l : ℕ} (X : Track m T) (Y : Track m U)

theorem unequal_mass (hl : 0 < l) (ht : 0 < t) (hd : 0 < d)
    (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (S : Finset (Fin m)) (hne : ∀ i ∈ S,
      stamp hd a z (X.x i / (l*span 8 (n*d) t)) ≠ stamp hd b z' (Y.x i / (l*span 8 (n*d) t)))
    (he : ∀ i, f (X.x i / l % (d * span 8 (n*d) t)) =
      g (Y.x i / l % (d * span 8 (n*d) t))) :
    512 * S.card ≤ 67*(T+U) + 128*l + 9*(l * span 8 (n*d) t) := by
  obtain ⟨paint,proper⟩ := (X.grid Y hl).coloring hl (X.bin_capacity hl) (Y.bin_capacity hl) S
  have cost (c : Fin l) : 512 * (S.filter (fun i => paint i = c)).card * l ≤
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
    let G := (Fine.subtrack X r).grid (Fine.subtrack Y r) (Nat.mul_pos hl hL)
    have hn (i) : stamp hd a z (P.x i / span 8 (n*d) t) ≠
        stamp hd b z' (Q.x i / span 8 (n*d) t) := by
      change stamp hd a z (X.x (r i) / l / _) ≠ stamp hd b z' (Y.x (r i) / l / _)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      exact hne _ (mem i).1
    have h := unequal_stream P Q G ht hd hf hg hL (Fine.subgrid X Y hl hL r hr hs)
      hn (fun i => he (r i))
    exact Fine.clear_cost h (Fine.exposure X Y hl hL r)
  have hh := sum_le_sum (s := univ) (fun c _ => cost c)
  rw [← sum_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at hh
  simp only [mem_univ, filter_true] at hh
  exact Nat.le_of_mul_le_mul_right (hh.trans_eq (Nat.mul_comm l _)) hl
end ToralAbC.Symbolic.DepthTwo
