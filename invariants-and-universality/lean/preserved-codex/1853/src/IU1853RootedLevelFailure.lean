import IU1853UnsyncedMatrix

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- Prefix every selected node by the same word. The factors may
still occupy different levels, including within one factor. -/
theorem DominatingMatrix.prepend {ι : Type} {c : (ι → BinNode) → Bool}
    {r : ι → BinNode} {k : ℕ} {b : Bool} (z : BinNode)
    (h : DominatingMatrix (fun x => c (fun i => z ++ x i)) r k b) :
    DominatingMatrix c (fun i => z ++ r i) (z.length + k) b := by
  obtain ⟨X,hd,hc⟩ := h
  refine ⟨fun i => (fun v => z ++ v) '' X i,?_,?_⟩
  · intro i y hy hp
    obtain ⟨u,rfl⟩ := hp
    rw [List.append_assoc,List.length_append] at hy
    obtain ⟨v,hv,w,hw⟩ :=
      hd i (r i ++ u) (Nat.add_left_cancel hy) (List.prefix_append _ _)
    refine ⟨z ++ v,⟨v,hv,rfl⟩,w,?_⟩
    rw [List.append_assoc z (r i) u,List.append_assoc,hw]
  · intro x hx
    choose v hv he using hx
    exact (congrArg c (funext he)).symm.trans (hc v hv)

/-- Translate the thinned levels to start at zero by working in a
single cone rooted on the first level. Any dominating matrix there
would give one for the original coloring on the original levels. -/
theorem root_failure {n : ℕ} (c : (Front n → BinNode) → Bool) (l : ℕ → ℕ)
    (hl : StrictMono l)
    (hbad : ∀ (j : ℕ) (r : Front n → BinNode), (∀ i,(r i).length = l j) →
      ∀ b : Bool, ¬ DominatingMatrix c r (l (j+1)) b) :
    ∃ (f : (Front n → BinNode) → Bool) (a : ℕ → ℕ), a 0 = 0 ∧ StrictMono a ∧
      ∀ (j : ℕ) (r : Front n → BinNode), (∀ i,(r i).length = a j) →
        ∀ b : Bool, ¬ DominatingMatrix f r (a (j+1)) b := by
  let z : BinNode := List.replicate (l 0) false
  let a (j : ℕ) := l j - l 0
  have ha (j : ℕ) : z.length + a j = l j := by
    rw [show z.length = l 0 from List.length_replicate ..]
    exact Nat.add_sub_of_le (hl.monotone (Nat.zero_le j))
  refine ⟨fun x => c (fun i => z ++ x i),a,Nat.sub_self _,?_,?_⟩
  · intro i j hij
    refine Nat.lt_of_add_lt_add_left (show z.length + a i < z.length + a j from ?_)
    rw [ha,ha]
    exact hl hij
  · intro j r hr b h
    apply hbad j (fun i => z ++ r i) (fun i => by rw [List.length_append,hr,ha]) b
    rw [← ha (j+1)]
    exact DominatingMatrix.prepend z h

#print axioms DominatingMatrix.prepend
#print axioms root_failure

end InvariantsUniversality.Return.CountableSeparation.Milliken
