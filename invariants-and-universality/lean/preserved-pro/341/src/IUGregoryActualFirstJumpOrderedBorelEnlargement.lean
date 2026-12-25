import IUGregoryActualInvariantBinaryBorelHull
import IUGregoryActualInjectiveFirstJumpOrderedTransfer

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.GregoryPairs
open scoped Classical
universe x w

/-- Only the binary bad relation is symmetrized. The outputs themselves
are ordered, can distinguish the two orders, and may have any standard
Borel value spaces. -/
theorem actual_rawFirstJump_extend_ordered_reads
    {X : Type x} [MeasurableSpace X] [StandardBorelSpace X] (F : Setoid X)
    (g : X → ValueList) (mg : Measurable g)
    (red : ∀ a b,F.r a b ↔ rawRangeSetoid.r (g a) (g b))
    {I : Type*} [Countable I] {W : I → Type w}
    [∀ i,MeasurableSpace (W i)] [∀ i,StandardBorelSpace (W i)]
    (read : ∀ i,PairApart rawRangeSetoid → W i) (mr : ∀ i,Measurable (read i))
    (inv : ∀ i (p q : PairApart rawRangeSetoid),
      rawRangeSetoid.r p.val.1 q.val.1 → rawRangeSetoid.r p.val.2 q.val.2 → read i p = read i q)
    (k : ∀ i,W i)
    (hom : ∀ i a b (h : ¬ rawRangeSetoid.r (g a) (g b)),read i ⟨(g a,g b),h⟩ = k i) :
    ∃ (H : Set ValueList) (f : X → H),
      MeasurableSet H ∧ (∀ p∈H,∀ q,rawRangeSetoid.r p q → q∈H) ∧ Measurable f ∧
      (∀ a b,F.r a b ↔ rawRangeSetoid.r (f a).val (f b).val) ∧
      ∀ i (a b c d : H) (ab : ¬ rawRangeSetoid.r a.val b.val)
        (cd : ¬ rawRangeSetoid.r c.val d.val),
        read i ⟨(a.val,b.val),ab⟩ = read i ⟨(c.val,d.val),cd⟩ := by
  let Dir (a b : ValueList) := ∃ h : ¬ rawRangeSetoid.r a b,
    ∃ i,read i ⟨(a,b),h⟩ ≠ k i
  let Bad (a b : ValueList) := Dir a b ∨ Dir b a
  have dirMeas : MeasurableSet {p : ValueList × ValueList | Dir p.1 p.2} := by
    let U : Set (PairApart rawRangeSetoid) := {p | ∃ i, read i p ≠ k i}
    have hU : MeasurableSet U := by
      have eq : U = ⋃ i, {p : PairApart rawRangeSetoid | read i p ≠ k i} := by
        ext p
        simp only [U,mem_ofPred_eq,mem_iUnion]
      rw [eq]
      exact MeasurableSet.iUnion fun i =>
        ((mr i) (measurableSet_singleton (k i))).compl
    have m := (MeasurableEmbedding.subtype_coe measurable_rawRangeSetoid.compl).measurableSet_image.mpr hU
    have eq : (Subtype.val : PairApart rawRangeSetoid → ValueList × ValueList) '' U =
        {p | Dir p.1 p.2} := by
      ext p
      constructor
      · rintro ⟨⟨q,h⟩,hq,rfl⟩
        exact ⟨h,hq⟩
      · rintro ⟨h,i,hi⟩
        exact ⟨⟨p,h⟩,⟨i,hi⟩,rfl⟩
    exact eq ▸ m
  have mBad : MeasurableSet {p : ValueList × ValueList | Bad p.1 p.2} :=
    dirMeas.union (dirMeas.preimage measurable_swap)
  have move (a a' b b' : ValueList) (h₁ : rawRangeSetoid.r a a')
      (h₂ : rawRangeSetoid.r b b') (h : Dir a b) : Dir a' b' := by
    obtain ⟨ne,i,hi⟩ := h
    have ne' : ¬ rawRangeSetoid.r a' b' := fun q => ne (rawRangeSetoid.trans h₁
      (rawRangeSetoid.trans q (rawRangeSetoid.symm h₂)))
    exact ⟨ne',i,fun eq => hi ((inv i ⟨(a,b),ne⟩ ⟨(a',b'),ne'⟩ h₁ h₂).trans eq)⟩
  have dirInv (a a' b b' : ValueList) (h₁ : rawRangeSetoid.r a a')
      (h₂ : rawRangeSetoid.r b b') : Dir a b ↔ Dir a' b' :=
    ⟨move _ _ _ _ h₁ h₂,move _ _ _ _ (rawRangeSetoid.symm h₁) (rawRangeSetoid.symm h₂)⟩
  have hA : AnalyticSet (range g) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image mg
  have freeDir (a b : X) : ¬ Dir (g a) (g b) := by
    rintro ⟨h,i,hi⟩
    exact hi (hom i a b h)
  have free : ∀ a∈range g,∀ b∈range g,¬ Bad a b := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ (h | h)
    · exact freeDir a b h
    · exact freeDir b a h
  have hBool : PolishSpace Bool := by
    let f : Bool→ℕ := fun x=>if x then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hi : Injective f := by
      intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (hf.isClosedEmbedding hi).polishSpace
  obtain ⟨H,mH,contains,saturated,noBad⟩ := actual_invariantAnalytic_pairAvoidance_borel_hull
    rawRangeSetoid measurable_rawRangeSetoid Bad mBad Or.symm
    (fun a a' b b' h₁ h₂ => or_congr (dirInv a a' b b' h₁ h₂) (dirInv b b' a a' h₂ h₁))
    (range g) hA free
  let f (a : X) : H := ⟨g a,contains (mem_range_self _)⟩
  refine ⟨H,f,mH,saturated,mg.subtype_mk,red,?_⟩
  intro i a b c d ab cd
  have exactRead (p q : H) (ne : ¬ rawRangeSetoid.r p.val q.val) :
      read i ⟨(p.val,q.val),ne⟩ = k i := by
    by_contra h
    exact noBad p.val p.property q.val q.property (Or.inl ⟨ne,i,h⟩)
  exact (exactRead a b ab).trans (exactRead c d cd).symm

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_rawFirstJump_extend_ordered_reads
