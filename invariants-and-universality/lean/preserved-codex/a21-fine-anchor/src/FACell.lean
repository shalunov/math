import FARate

/-! One occupied pair of physical fine cells. Their equality relations
are transported separately, so only the two rank seeds are compared. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable {m p q T U n d t : ℕ} {a b : Fin n} {z z' : Bool}
    {A : Type} {f g : ℕ → A}
variable (X : Track m T) (Y : Track m U) (G : Replacement.Grid m p q)

theorem span_gap (c : G.Used) {i j : Fin m} (hi : i ∈ G.group c) (hj : j ∈ G.group c) :
    X.x j + 1 ≤ X.x i + G.width X.localIndex c := by
  have a := G.inside X.localIndex c hi
  have b := G.inside X.localIndex c hj
  have hc := G.span_ends X.localIndex c
  rw [X.local_val] at a b
  have := X.lo i
  have := X.lo j
  omega

theorem cell_weight (ht : 0 < t) (hne : a ≠ b)
    (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (hx : ∀ i, X.x i < d * span 8 (n*d) t) (hy : ∀ i, Y.x i < d * span 8 (n*d) t)
    (hG : ∀ i j, G.cell i = G.cell j →
      X.bin hL i = X.bin hL j ∧ Y.bin hL i = Y.bin hL j)
    (he : ∀ i, f (X.x i) = g (Y.x i)) (c : G.Used) :
    512 * (G.group c).card + 128 ≤
      64 * (G.width X.localIndex c + G.width Y.localIndex c) + 3 * span 8 (n*d) t := by
  let e := G.enum c
  have mem (i) : e i ∈ G.group c := G.enum_mem c i
  have hn : 0 < (G.group c).card := card_pos.mpr (G.occupied c)
  have hc (i j) := hG (e i) (e j)
    (((G.mem_group _ _).mp (mem i)).trans ((G.mem_group _ _).mp (mem j)).symm)
  obtain ⟨u,sx,ex⟩ := X.stripe hL hx e e.strictMono hn (fun i j => (hc i j).1)
  obtain ⟨v,sy,ey⟩ := Y.stripe hL hy e e.strictMono hn (fun i j => (hc i j).2)
  have hd : rank a (order z u) ≠ rank b (order z' v) := fun h => hne (rank_inj h).1
  have eq (i j) :
      letter 8 (run 8 t (rank a (order z u)).val) (X.x (e i) % span 8 (n*d) t) =
      letter 8 (run 8 t (rank a (order z u)).val) (X.x (e j) % span 8 (n*d) t) ↔
      letter 8 (run 8 t (rank b (order z' v)).val) (Y.x (e i) % span 8 (n*d) t) =
      letter 8 (run 8 t (rank b (order z' v)).val) (Y.x (e j) % span 8 (n*d) t) := by
    rw [← hf u _ (Nat.mod_lt _ hL) _ (Nat.mod_lt _ hL),
        ← hg v _ (Nat.mod_lt _ hL) _ (Nat.mod_lt _ hL),
        ex,ex,ey,ey,he,he]
  obtain ⟨i,j,bound⟩ := encoded_rate ht hd _ _ hn sx sy eq
  have dx := span_gap X G c (mem i) (mem j)
  have dy := span_gap Y G c (mem i) (mem j)
  have xi := ex i
  have xj := ex j
  have yi := ey i
  have yj := ey j
  omega
end ToralAbC.Symbolic.DepthOne.Fine
