import FSMetric
import FSCrop

/-! The fresh margins of a single twisted 1-subsection. The start and end
positions of the two cuts and the two residues are independent. -/
noncomputable section
namespace ToralAbC.Symbolic.Spacer
open Decoration

def framed (n : ℕ) (a : Angle) (l m d : ℕ) (w : List Letter) : Frame Letter :=
  ⟨List.replicate (a.q - residue n a m d) beginMark,
   repeatWord (l - 1) w, List.replicate (residue n a m d) endMark⟩

variable {n l m d o L : ℕ} {a : Angle} {w : List Letter}

theorem read_framed : (framed n a l m d w).read = block n a l m d w := rfl

theorem fresh_count : (framed n a l m d w).margins = a.q := by
  have hr : residue n a m d < a.q := Nat.mod_lt _ a.pos
  simp only [Frame.margins, framed, List.length_replicate]
  omega

theorem block_size (hl : 2 ≤ l) (hw : w.length = a.q) :
    (block n a l m d w).length = l * a.q ∧
    (framed n a l m d w).margins = a.q ∧
    (framed n a l m d w).body.length = (l - 1) * a.q :=
  ⟨block_length n a hl m d hw, fresh_count, by simp only [framed, repeat_length, hw]⟩

def blockCore (n : ℕ) (a : Angle) (l m d : ℕ) (w : List Letter) (o L : ℕ) :=
  (framed n a l m d w).core o L

theorem blockCore_eq :
    blockCore n a l m d w o L =
    crop (repeatWord (l - 1) w) (o - (a.q - residue n a m d))
      (L - (a.q - residue n a m d - o)) := by
  simp only [blockCore, Frame.core, framed, List.length_replicate]

/-- Membership of a retained occurrence in original block coordinates. -/
theorem physical_positions (i : Fin (crop (block n a l m d w) o L).length) :
    (∃ j, (framed n a l m d w).embed o L j = i) ↔
    a.q - residue n a m d ≤ o + i.val ∧
    o + i.val < a.q - residue n a m d + (l - 1) * w.length := by
  have h := (framed n a l m d w).in_body o L i
  simpa only [framed, List.length_replicate, repeat_length] using h

theorem block_delete :
    (blockCore n a l m d w o L).Sublist (crop (block n a l m d w) o L) ∧
    (crop (block n a l m d w) o L).length - (blockCore n a l m d w o L).length ≤ a.q :=
  ⟨(framed n a l m d w).retained o L,
    ((framed n a l m d w).removed_le o L).trans_eq fresh_count⟩

theorem long_core (hl : 2 ≤ l)
    (h : Real.sqrt l * a.q ≤ ((crop (block n a l m d w) o L).length : ℝ)) :
    0 < (blockCore n a l m d w o L).length := by
  have h₁ : 1 < Real.sqrt l := by
    have ht : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
    simpa using Real.sqrt_lt_sqrt zero_le_one ht
  have hq : (0 : ℝ) < a.q := by exact_mod_cast a.pos
  have hc : (a.q : ℝ) < (crop (block n a l m d w) o L).length :=
    lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right h₁ hq) h
  have hnat : a.q < (crop (block n a l m d w) o L).length := by exact_mod_cast hc
  have hcap := (block_delete (n := n) (a := a) (l := l) (m := m) (d := d)
    (w := w) (o := o) (L := L)).2
  omega

variable {m' d' p K : ℕ} {v : List Letter}

/-- Exact restriction using the two physical embeddings, including a bound
for every matching before optimization. -/
theorem block_restriction {k : ℕ}
    (M : Match (crop (block n a l m d w) o L) (crop (block n a l m' d' v) p K) k) :
    let F := framed n a l m d w
    let G := framed n a l m' d' v
    let S := surviving (x := F.core o L) (y := G.core p K) M (F.embed o L) (G.embed p K)
    k ≤ S.card + a.q + a.q ∧
    ∃ N : Match (F.core o L) (G.core p K) S.card, ∀ i,
      F.embed o L (N.left i) = M.left (S.orderEmbOfFin rfl i) ∧
      G.embed p K (N.right i) = M.right (S.orderEmbOfFin rfl i) := by
  intro F G S
  obtain ⟨bound, N⟩ := restrict_pairs M (F.embed o L) (G.embed p K)
    (F.embed_get o L) (G.embed_get p K)
  exact ⟨bound.trans (Nat.add_le_add
    (Nat.add_le_add (le_refl S.card) ((F.removed_le o L).trans_eq fresh_count))
    ((G.removed_le p K).trans_eq fresh_count)), N⟩

/-- The spacer term alone, with no hypothesis on separation inside the cores.
The length tests are on the actual cuts, even if take truncates at the end. -/
theorem long_block_loss (hl : 2 ≤ l) (hw : w.length = a.q) (hv : v.length = a.q)
    (h : Real.sqrt l * a.q ≤ ((crop (block n a l m d w) o L).length : ℝ))
    (h' : Real.sqrt l * a.q ≤ ((crop (block n a l m' d' v) p K).length : ℝ)) :
    (block n a l m d w).length = l * a.q ∧
    (block n a l m' d' v).length = l * a.q ∧
    0 < (blockCore n a l m d w o L).length ∧
    0 < (blockCore n a l m' d' v p K).length ∧
    fbar (blockCore n a l m d w o L) (blockCore n a l m' d' v p K) - 2 / Real.sqrt l ≤
    fbar (crop (block n a l m d w) o L) (crop (block n a l m' d' v) p K) := by
  have hc := long_core hl h
  have hc' := long_core hl h'
  refine ⟨block_length n a hl m d hw, block_length n a hl m' d' hv, hc, hc', ?_⟩
  have hu := block_delete (n := n) (a := a) (l := l) (m := m) (d := d) (w := w) (o := o) (L := L)
  have hv' := block_delete (n := n) (a := a) (l := l) (m := m') (d := d') (w := v) (o := p) (L := K)
  apply deletion_ratio hu.1 hv'.1 hu.2 hv'.2
  · exact Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < l by omega))
  · exact Nat.add_pos_left (hc.trans_le hu.1.length_le) _
  · rw [Nat.cast_add, Nat.cast_add, mul_add]
    exact add_le_add h h'

end ToralAbC.Symbolic.Spacer
