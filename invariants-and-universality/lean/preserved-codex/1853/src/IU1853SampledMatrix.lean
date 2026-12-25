import IU1853SuccessorDensities

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Select a single extension of every node of the earlier sampled
level. Truncation to that level recovers the original node, so these
same factors form a matrix for both schedules. -/
theorem sampled_matrix {ι : Type} {a n : ℕ → ℕ} (ha : StrictMono a) (hn : StrictMono n)
    {l L : ℕ} (hl : l ≤ L) :
    ∃ M : ι → Set BinNode, OnLevel a (n L) M ∧ Covers a (n l) M ∧
      (∀ i, Set.InjOn (fun z : BinNode => z.take (a (n l))) (M i)) ∧
      OnLevel (sampled a n) (L+1) M ∧ Covers (sampled a n) (l+1) M := by
  let M (_ : ι) := padLevel (a (n L)) '' {u : BinNode | u.length = a (n l)}
  have hle := ha.monotone (hn.monotone hl)
  have hlevel : OnLevel a (n L) M := by
    rintro _ _ ⟨u,hu,rfl⟩
    exact padLevel_length ((show u.length = a (n l) from hu).trans_le hle)
  have hcover : Covers a (n l) M :=
    fun _ u hu => ⟨padLevel (a (n L)) u,⟨u,hu,rfl⟩,padLevel_prefix _ _⟩
  have recover (u : BinNode) (hu : u.length = a (n l)) :
      (padLevel (a (n L)) u).take (a (n l)) = u := by
    rw [← hu]
    exact (List.prefix_iff_eq_take.1 (padLevel_prefix _ _)).symm
  refine ⟨M,hlevel,hcover,?_,hlevel,hcover⟩
  rintro _ _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  exact congrArg (padLevel (a (n L))) ((recover u hu).symm.trans (he.trans (recover v hv)))

#print axioms sampled_matrix

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
