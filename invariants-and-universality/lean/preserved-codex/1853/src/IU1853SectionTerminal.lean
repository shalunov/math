import IU1853SectionTransfer

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- The precise remaining lower-dimensional obstruction, on the
same sampled levels. Each representative belongs to the actual tree.
In the negative test the root heights may differ. -/
def SampledObstruction (ι : Type) (s : ℕ → ℕ) : Prop :=
  ∃ f : (ι → BinNode) → Bool,
    (∀ M, (∀ i, ∀ x ∈ M i, InTree s x) → Covers s 1 M →
      ∃ z, InProduct M z ∧ f z = true) ∧
    (∀ d (r : ι → BinNode), (∀ i, ∃ j < d, (r i).length = s j) →
      ∀ M, (∀ i, ∀ x ∈ M i, InTree s x) → CoversAbove s d r M →
        ∃ z, InProduct M z ∧ f z = false)

theorem lower_failure_on_sampled [Nonempty ι] {s : ℕ → ℕ}
    (hs : StrictMono s) (hf : LowerFailure ι s) : SampledObstruction ι s := by
  obtain ⟨f,hpos,hneg⟩ := hf
  refine ⟨f,?_,?_⟩
  · intro M _ hm
    by_contra hn
    apply hpos
    exact ⟨M,fun i x hx _ => hm i x hx,
      fun z hz => Bool.eq_false_of_not_eq_true fun he => hn ⟨z,hz,he⟩⟩
  · rintro (_ | j) r hr M _ hm
    · obtain ⟨i⟩ := ‹Nonempty ι›
      obtain ⟨_,h,_⟩ := hr i
      exact False.elim (Nat.not_lt_zero _ h)
    · let r' (i : ι) := padLevel (s j) (r i)
      have he (i : ι) : (r' i).length = s j := by
        obtain ⟨q,hq,he⟩ := hr i
        exact padLevel_length (he.trans_le (hs.monotone (Nat.le_of_lt_succ hq)))
      by_contra hn
      apply hneg j r' he
      exact ⟨M,fun i x hx hp => hm i x hx ((padLevel_prefix _ _).trans hp),
        fun z hz => Bool.eq_true_of_not_eq_false fun e => hn ⟨z,hz,e⟩⟩

/-- The original conclusion of 3.16 or a concrete unsolved instance
one dimension lower, extracted by compactness on the actual sampled
sequence. No higher-dimensional partition theorem is assumed. -/
theorem section_goal_or_sampled_obstruction [Finite ι] [Nonempty ι]
    (ha : StrictMono a) (hb : StrictMono b) (hp : Normalized a b P)
    (hno : NoAvoidProduct a b P) (k : ℕ) {t : BinNode} (ht : InTree b t) :
    SectionGoal a b P k t ∨ ∃ n X, SectionSequence a b P k t n X ∧
      StrictMono (splitSchedule a n) ∧ splitSchedule a n 0 = a 0 ∧
      (∀ j, splitSchedule a n (j+1) = a (n (j+1))) ∧
      SampledObstruction ι (splitSchedule a n) := by
  by_cases h : SectionGoal a b P k t
  · exact Or.inl h
  obtain ⟨n,X,hs⟩ := section_sequence ha hb hp hno k ht
  have hs' := splitSchedule_strict ha hs.2.1
  refine Or.inr ⟨n,X,hs,hs',rfl,fun _ => rfl,lower_failure_on_sampled hs' ?_⟩
  apply (finite_split_or_failure ι hs').resolve_left
  rintro ⟨l,hl,hf⟩
  exact section_failure_excludes_split ha hb hs h l hl hf

/-- Lemma 3.16 when the earlier product has one factor. The uniform
finite dichotomy in this dimension comes from the one-factor proof. -/
theorem section_goal_one [Unique ι] (ha : StrictMono a) (hb : StrictMono b)
    (hp : Normalized a b P) (hno : NoAvoidProduct a b P) (k : ℕ)
    {t : BinNode} (ht : InTree b t) : SectionGoal a b P k t := by
  obtain ⟨n,X,hs⟩ := section_sequence ha hb hp hno k ht
  obtain ⟨l,hl,hf⟩ := finite_split_one ι (splitSchedule_strict ha hs.2.1)
  by_contra h
  exact section_failure_excludes_split ha hb hs h l hl hf

#print axioms lower_failure_on_sampled
#print axioms section_goal_or_sampled_obstruction
#print axioms section_goal_one

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
