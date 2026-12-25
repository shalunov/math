import IU1853SuccessorDensities
import IU1853SampledDichotomy

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- In one coordinate the absence of a true matrix above every
first-level root forces a false extension in every first-level cone.
These extensions together give the required false matrix at the root. -/
theorem lower_failure_impossible {ι : Type} [Unique ι] {s : ℕ → ℕ}
    (hs : StrictMono s) : ¬ LowerFailure ι s := by
  rintro ⟨f,hfalse,htrue⟩
  let c (x : BinNode) := f (fun _ => x)
  have one (z : ι → BinNode) : f z = c (z default) := by
    apply congrArg f
    funext i
    exact congrArg z (Subsingleton.elim i default)
  apply hfalse
  refine ⟨fun _ => {x | s 1 < x.length ∧ c x = false},?_,?_⟩
  · intro i y hy _
    by_contra hmiss
    apply htrue 1 (fun _ => y) (fun _ => hy)
    refine ⟨fun _ => {x | y <+: x ∧ x.length = s (1+1)},?_,?_⟩
    · exact fun _ x hx hp => ⟨x,⟨hp,hx⟩,List.prefix_rfl⟩
    · intro z hz
      obtain ⟨hp,he⟩ := hz default
      rw [one]
      apply Bool.eq_true_of_not_eq_false
      intro heq
      exact hmiss ⟨z default,⟨(hs (Nat.lt_succ_self 1)).trans_eq he.symm,heq⟩,hp⟩
  · exact fun z hz => (one z).trans (hz default).2

/-- The finite matrix dichotomy on the sampled schedule in one dimension. -/
theorem finite_split_one (ι : Type) [Unique ι] {s : ℕ → ℕ} (hs : StrictMono s) :
    ∃ l ≥ 2, FiniteSplit ι s l :=
  (finite_split_or_failure ι hs).resolve_right (lower_failure_impossible hs)

#print axioms lower_failure_impossible
#print axioms finite_split_one

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
