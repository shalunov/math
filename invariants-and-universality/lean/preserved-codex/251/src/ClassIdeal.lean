import Base

/-! Relative Borel sets, the chain condition, and passage from a class to the
ambient space in Least-Supports, lines 1039–1051 and 1206–1210. -/

open Set

namespace LS.IdealPrime

structure SmallIdeal (Y : Type*) where
  small : Set Y → Prop
  empty : small ∅
  mono : ∀ {a b}, a ⊆ b → small b → small a
  union : ∀ a : ℕ → Set Y, (∀ n, small (a n)) → small (⋃ n, a n)
  proper : ¬ small Set.univ

variable {Y : Type*}

theorem SmallIdeal.sUnion (I : SmallIdeal Y) {S : Set (Set Y)}
    (hc : S.Countable) (hs : ∀ a ∈ S, I.small a) : I.small (⋃₀ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · rw [sUnion_empty]
    exact I.empty
  obtain ⟨a, rfl⟩ := hc.exists_eq_range hn
  rw [sUnion_range]
  exact I.union a fun n => hs _ (mem_range_self n)

theorem SmallIdeal.union₂ (I : SmallIdeal Y) {a b : Set Y}
    (ha : I.small a) (hb : I.small b) : I.small (a ∪ b) := by
  rw [← sUnion_singleton b, ← sUnion_insert]
  apply I.sUnion (by simp)
  simp [ha, hb]

/-- Pull back along the inclusion into Y. The class need not be Borel in Y. -/
def liftIdeal (C : Set Y) (I : SmallIdeal C) : SmallIdeal Y where
  small a := I.small (Subtype.val ⁻¹' a)
  empty := I.empty
  mono h := I.mono (preimage_mono h)
  union a h := by
    rw [preimage_iUnion]
    exact I.union _ h
  proper := I.proper

variable [MeasurableSpace Y]

def CCC (I : SmallIdeal Y) : Prop :=
  ∀ S : Set (Set Y), (∀ a ∈ S, MeasurableSet a ∧ ¬ I.small a) →
    S.Pairwise (fun a b => I.small (a ∩ b)) → S.Countable

def DisjointCCC (I : SmallIdeal Y) : Prop :=
  ∀ S : Set (Set Y), (∀ a ∈ S, MeasurableSet a ∧ ¬ I.small a) →
    S.Pairwise (fun a b => Disjoint a b) → S.Countable

theorem lift_ccc {C : Set Y} {I : SmallIdeal C} (h : CCC I) : CCC (liftIdeal C I) := by
  intro S hs hp
  let t := fun a : Set Y => (Subtype.val : C → Y) ⁻¹' a
  have inj : InjOn t S := by
    intro a ha b hb heq
    by_contra hn
    have hi : I.small (t a ∩ t b) := hp ha hb hn
    rw [heq, inter_self] at hi
    exact (hs b hb).2 hi
  refine countable_of_injective_of_countable_image inj (h _ ?_ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(hs a ha).1.preimage measurable_subtype_coe, (hs a ha).2⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hn
    exact hp ha hb (fun e => hn (congrArg t e))

omit [MeasurableSpace Y] in
theorem maximal_disjoint (R : Set (Set Y)) :
    ∃ T ⊆ R, T.Pairwise (fun a b => Disjoint a b) ∧
      ∀ a ∈ R, (∀ b ∈ T, Disjoint a b) → a ∈ T := by
  let F : Set (Set (Set Y)) :=
    {T | T ⊆ R ∧ T.Pairwise (fun a b => Disjoint a b)}
  have chain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ t ∈ c, t ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ ht => subset_sUnion_of_mem ht⟩
    · rintro a ⟨t, ht, ha⟩
      exact (hc ht).1 ha
    · rintro a ⟨t, ht, ha⟩ b ⟨u, hu, hb⟩ hne
      rcases hch.total ht hu with h | h
      · exact (hc hu).2 (h ha) hb hne
      · exact (hc ht).2 ha (h hb) hne
  obtain ⟨T, ht, hmax⟩ := zorn_subset F chain
  refine ⟨T, ht.1, ht.2, ?_⟩
  intro a ha hdis
  by_contra hn
  have hi : insert a T ∈ F :=
    ⟨insert_subset ha ht.1, ht.2.insert_of_notMem hn fun b hb =>
      ⟨hdis b hb, (hdis b hb).symm⟩⟩
  exact hn (hmax hi (subset_insert _ _) (mem_insert _ _))

/-- A maximal disjoint family of positive measurable refinements is countable.
Choose one member of S above each refinement. Any member not chosen would
remain positive after deleting all refinements, contradicting maximality. -/
theorem DisjointCCC.ccc {I : SmallIdeal Y} (h : DisjointCCC I) : CCC I := by
  classical
  intro S hs hp
  let R := {b : Set Y | (MeasurableSet b ∧ ¬ I.small b) ∧ ∃ a ∈ S, b ⊆ a}
  obtain ⟨T, ht, hd, hmax⟩ := maximal_disjoint R
  have hc : T.Countable := h T (fun _ hb => (ht hb).1) hd
  have : Countable T := hc.to_subtype
  choose owner ho hsub using fun b : T => (ht b.property).2
  apply (countable_range owner).mono
  intro a ha
  by_contra hn
  have hsmall : I.small (a ∩ ⋃₀ T) := by
    rw [sUnion_eq_iUnion, inter_iUnion, ← sUnion_range]
    apply I.sUnion (countable_range _)
    rintro _ ⟨b, rfl⟩
    exact I.mono (inter_subset_inter_right _ (hsub b))
      (hp ha (ho b) (fun he => hn ⟨b, he.symm⟩))
  have hpos : ¬ I.small (a \ ⋃₀ T) := by
    intro he
    apply (hs a ha).2
    apply I.mono _ (I.union₂ hsmall he)
    intro x hx
    by_cases hx' : x ∈ ⋃₀ T
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨hx, hx'⟩
  have hr : a \ ⋃₀ T ∈ R :=
    ⟨⟨(hs a ha).1.diff (MeasurableSet.sUnion hc fun _ hb => (ht hb).1.1), hpos⟩,
      a, ha, sdiff_subset⟩
  have hin := hmax _ hr (fun _ hb => disjoint_sdiff_left.mono_right (subset_sUnion_of_mem hb))
  apply hpos
  apply I.mono _ I.empty
  exact fun _ hx => (hx.2 (subset_sUnion_of_mem hin hx)).elim

end LS.IdealPrime
