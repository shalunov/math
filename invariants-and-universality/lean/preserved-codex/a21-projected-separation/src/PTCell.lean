import PTStamp

/-! An occupied pair of unequal fine ranks on the globally lifted streams.
The encoder comparison is invoked after reducing each cell to its own turn. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable {m p q T U n d t : ℕ} {a b : Fin n} {z z' : Bool}
    {A : Type} {f g : ℕ → A}

theorem unequal_cell (X : Track m T) (Y : Track m U) (G : Replacement.Grid m p q)
    (ht : 0 < t) (hd : 0 < d) (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (hG : ∀ i j, G.cell i = G.cell j →
      X.bin hL i = X.bin hL j ∧ Y.bin hL i = Y.bin hL j)
    (hne : ∀ i, stamp hd a z (X.x i / span 8 (n*d) t) ≠
      stamp hd b z' (Y.x i / span 8 (n*d) t))
    (he : ∀ i, f (X.x i % (d * span 8 (n*d) t)) = g (Y.x i % (d * span 8 (n*d) t)))
    (c : G.Used) :
    512 * (G.group c).card + 128 ≤
      64 * (G.width X.localIndex c + G.width Y.localIndex c) + 3 * span 8 (n*d) t := by
  let e := G.enum c
  have mem (i) : e i ∈ G.group c := G.enum_mem c i
  have hn : 0 < (G.group c).card := card_pos.mpr (G.occupied c)
  have hc (i j) := hG (e i) (e j)
    (((G.mem_group _ _).mp (mem i)).trans ((G.mem_group _ _).mp (mem j)).symm)
  obtain ⟨u,sx,ex⟩ := X.stripe hL
    (fun i => (X.hi i).trans_le (Nat.le_mul_of_pos_right _ hL)) e e.strictMono hn
    (fun i j => (hc i j).1)
  obtain ⟨v,sy,ey⟩ := Y.stripe hL
    (fun i => (Y.hi i).trans_le (Nat.le_mul_of_pos_right _ hL)) e e.strictMono hn
    (fun i j => (hc i j).2)
  have hr := hne (e ⟨0,hn⟩)
  rw [cell_floor hL (ex ⟨0,hn⟩), cell_floor hL (ey ⟨0,hn⟩)] at hr
  have eq (i j) :
      letter 8 (run 8 t (stamp hd a z u.val).val) (X.x (e i) % span 8 (n*d) t) =
      letter 8 (run 8 t (stamp hd a z u.val).val) (X.x (e j) % span 8 (n*d) t) ↔
      letter 8 (run 8 t (stamp hd b z' v.val).val) (Y.x (e i) % span 8 (n*d) t) =
      letter 8 (run 8 t (stamp hd b z' v.val).val) (Y.x (e j) % span 8 (n*d) t) := by
    rw [← cyclic_cells hd hf u.val _ (Nat.mod_lt _ hL) _ (Nat.mod_lt _ hL),
        ← cyclic_cells hd hg v.val _ (Nat.mod_lt _ hL) _ (Nat.mod_lt _ hL),
        ex,ex,ey,ey,he,he]
  obtain ⟨i,j,bound⟩ := Fine.encoded_rate ht hr _ _ hn sx sy eq
  have dx := Fine.span_gap X G c (mem i) (mem j)
  have dy := Fine.span_gap Y G c (mem i) (mem j)
  have xi := ex i
  have xj := ex j
  have yi := ey i
  have yj := ey j
  omega

theorem unequal_stream (X : Track m (T+2)) (Y : Track m (U+2))
    (G : Replacement.Grid m p q) (ht : 0 < t) (hd : 0 < d)
    (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (hG : ∀ i j, G.cell i = G.cell j →
      X.bin hL i = X.bin hL j ∧ Y.bin hL i = Y.bin hL j)
    (hne : ∀ i, stamp hd a z (X.x i / span 8 (n*d) t) ≠
      stamp hd b z' (Y.x i / span 8 (n*d) t))
    (he : ∀ i, f (X.x i % (d * span 8 (n*d) t)) = g (Y.x i % (d * span 8 (n*d) t))) :
    512 * m ≤ 64 * (T + U + 2) + 3 * (Fintype.card G.Used * span 8 (n*d) t) := by
  by_cases hm : m = 0
  · subst m; exact Nat.zero_le _
  have pos : 0 < Fintype.card G.Used :=
    Fintype.card_pos_iff.mpr ⟨G.cell ⟨0,Nat.pos_of_ne_zero hm⟩⟩
  have hsum := sum_le_sum (s := univ)
    (fun c _ => unequal_cell X Y G ht hd hf hg hL hG hne he c)
  rw [sum_add_distrib, ← mul_sum, G.mass, sum_const, smul_eq_mul,
      sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,
      card_univ, Nat.mul_comm _ 128, ← Nat.mul_assoc _ 3, Nat.mul_comm _ 3,
      Nat.mul_assoc 3] at hsum
  have h₁ := G.span_sum X.localIndex
  have h₂ := G.span_sum Y.localIndex
  omega
end ToralAbC.Symbolic.DepthTwo
