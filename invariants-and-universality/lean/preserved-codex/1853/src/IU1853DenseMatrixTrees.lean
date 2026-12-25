import IU1853LevelMatrix

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- From matrices dominating every level of the fixed cones, select
synchronized strong trees. Each next matrix dominates the immediate
successors of all the nodes selected at the preceding stage. -/
theorem trees_from_dense_matrices {n m : ℕ} (c : (Front n → BinNode) → Bool)
    (r : Front n → BinNode) (hr : ∀ i, (r i).length = m) (b : Bool)
    (h : ∀ k, m ≤ k → DenseLevelMatrix c r k b) :
    ∃ D : Front n → Tree, Synchronized D ∧
      ∀ (k : ℕ) (w : Front n → BinNode), (∀ i, (w i).length = k) →
        c (fun i => (D i).val (w i)) = b := by
  classical
  let K := {k : ℕ // m ≤ k}
  have hm (a : K) := h a.val a.property
  unfold DenseLevelMatrix at hm
  choose L hL X hX hd hc using hm
  let step (a : K) : K := ⟨L a + 1,(a.property.trans (hL a)).trans (Nat.le_succ _)⟩
  let k : ℕ → K := Nat.rec (motive := fun _ => K) ⟨m,le_rfl⟩ (fun _ a => step a)
  let l (t : ℕ) := L (k t)
  have hl : StrictMono l := strictMono_nat_of_lt_succ (fun t => hL (k (t+1)))
  have roots (i : Front n) : Nonempty ↥(X (k 0) i) := by
    obtain ⟨x,hx,_⟩ := hd (k 0) i (r i) (hr i) List.prefix_rfl
    exact ⟨⟨x,hx⟩⟩
  have children (i : Front n) (x : BinNode) (d : Bool) (y : X (k x.length) i) :
      ∃ z : X (k (x ++ [d]).length) i, y.val ++ [d] <+: z.val := by
    rw [List.length_append,List.length_singleton]
    obtain ⟨hy,hp⟩ := hX (k x.length) i y.val y.property
    have he : (y.val ++ [d]).length = (k (x.length+1)).val := by
      rw [List.length_append,List.length_singleton,hy]
    obtain ⟨z,hz,hq⟩ :=
      hd (k (x.length+1)) i _ he (hp.trans (List.prefix_append _ _))
    exact ⟨⟨z,hz⟩,hq⟩
  choose child hchild using children
  let pick (i : Front n) : (x : BinNode) → ↥(X (k x.length) i) :=
    List.reverseRec (motive := fun x : BinNode => ↥(X (k x.length) i))
      (Classical.choice (roots i)) (child i)
  let φ (i : Front n) (x : BinNode) := (pick i x).val
  have hlen (i : Front n) (x : BinNode) : (φ i x).length = l x.length :=
    (hX _ i _ (pick i x).property).1
  have hstrong (i : Front n) : StrongBinary (φ i) := by
    have hp (x : BinNode) (d : Bool) : φ i x ++ [d] <+: φ i (x ++ [d]) := by
      unfold φ pick
      rw [List.reverseRec_concat]
      exact hchild i x d (pick i x)
    obtain ⟨hi,hp'⟩ := strong_from_children hl (hlen i) hp
    exact ⟨hi,hp',l,hl,hlen i⟩
  let D (i : Front n) : Tree := ⟨φ i,hstrong i⟩
  refine ⟨D,?_,?_⟩
  · intro i j t
    exact (hlen i (List.replicate t false)).trans (hlen j (List.replicate t false)).symm
  · intro t w hw
    apply hc (k t)
    intro i
    rw [← hw i]
    exact (pick i (w i)).property

#print axioms trees_from_dense_matrices

end InvariantsUniversality.Return.CountableSeparation.Milliken
