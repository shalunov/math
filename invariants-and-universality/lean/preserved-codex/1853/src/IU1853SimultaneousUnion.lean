import IU1853OpenFailure

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- At an m-level approximation, decide each of the first m+1 sets
on every subtree starting with that approximation. -/
def UnionDecision (X : ℕ → Set Tree) (m : ℕ) (a : Set BinNode) (T : Tree) : Prop :=
  ∀ i ≤ m, Accept (X i) m a T ∨ Accept (X i)ᶜ m a T

theorem union_decision_persistent (X : ℕ → Set Tree) : Persistent (UnionDecision X) := by
  intro m a T U h hu i hi
  exact (h i hi).imp (fun ha => accept_persistent _ ha hu)
    (fun ha => accept_persistent _ ha hu)

/-- Decide a single Ramsey set for a specified approximation.
Amalgamation lifts the local decision while fixing the ambient depth. -/
theorem ramsey_at_depth {O : Set Tree} (ho : TreeRamsey O)
    {m d : ℕ} {S T : Tree} (h : AtDepth m d S T) :
    ∃ W, Refines d W T ∧
      (Accept O m (approx m S) W ∨ Accept Oᶜ m (approx m S) W) := by
  obtain ⟨V,hv⟩ := ho m S
  have hr : Refines m V S := hv.elim And.left And.left
  obtain ⟨_,R,rfl,rfl⟩ := depth_congr h (hr.1.trans h.1) hr.2
  obtain ⟨W,hw,ha⟩ := amalgamate T R m
  have hlocal (U : Tree) (hu : Subtree U W) (he : approx m U = approx m S) :
      Refines m U (compose T R) := by
    have he' := (approx_eq_iff.1 he).trans hr.2.symm
    exact ⟨ha U hu he',he'⟩
  refine ⟨W,hw,?_⟩
  rcases hv with ⟨_,hy⟩ | ⟨_,hn⟩
  · exact Or.inl fun U hu he => hy U (hlocal U hu he)
  · exact Or.inr fun U hu he => hn U (hlocal U hu he)

/-- Keep the same ambient depth at every finite thinning. The original
approximation is still realized at this depth by A.3(a). -/
theorem finite_union_decisions (X : ℕ → Set Tree) (hx : ∀ i, TreeRamsey (X i))
    {m d : ℕ} {S T : Tree} (h : AtDepth m d S T) (k : ℕ) :
    ∃ W, Refines d W T ∧ ∀ i < k,
      Accept (X i) m (approx m S) W ∨ Accept (X i)ᶜ m (approx m S) W := by
  induction k with
  | zero => exact ⟨T,⟨subset_rfl,fun _ _ => rfl⟩,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨V,hv,hprev⟩ := ih
    obtain ⟨U,hu,he⟩ := agree_at_depth h hv
    obtain ⟨W,hw,hnext⟩ := ramsey_at_depth (hx k) hu
    rw [he.approx_eq] at hnext
    refine ⟨W,hw.trans hv,?_⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact (hprev i hlt).imp (fun ha => accept_persistent _ ha hw.1)
        (fun ha => accept_persistent _ ha hw.1)
    · exact hnext

/-- Simultaneous thinning for Todorcevic, Lemma 4.37. -/
theorem union_decisions (X : ℕ → Set Tree) (hx : ∀ i, TreeRamsey (X i))
    (n : ℕ) (T : Tree) :
    ∃ W, Refines n W T ∧ ∀ (m d : ℕ) (S : Tree), n ≤ d → AtDepth m d S W →
      UnionDecision X m (approx m S) W := by
  refine stem_fusion (P := UnionDecision X) (n := n) (union_decision_persistent X) ?_ T
  intro m d S V _ h
  obtain ⟨W,hw,hd⟩ := finite_union_decisions X hx h (m+1)
  exact ⟨W,hw,fun i hi => hd i (Nat.lt_succ_of_le hi)⟩

#print axioms union_decision_persistent
#print axioms ramsey_at_depth
#print axioms finite_union_decisions
#print axioms union_decisions

end InvariantsUniversality.Return.CountableSeparation.Milliken
