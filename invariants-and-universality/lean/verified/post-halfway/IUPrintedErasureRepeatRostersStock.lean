import IUPrintedErasureRecordSemanticsStock
import Mathlib.Data.Nat.Pairing

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal
noncomputable section
set_option maxHeartbeats 2600000
variable {b : Ordinal.{u}} {r : Rank b}

/-- Pulling a raw record back along its earlier index functions. -/
def rewriteRecord (f : ∀ _q : Rank b,ℕ→ℕ) (P : PlacementRecord r) :
    PlacementRecord r :=
  (P.1,P.2.map fun p=>(p.1,f p.1.1 p.2))

def rewriteRaw (f : ∀ _q : Rank b,ℕ→ℕ) (x : RawPlacementPresentation b) :
    RawPlacementPresentation b := fun r i P=>x r (f r i) (rewriteRecord f P)

theorem rewriteRecord_surj (f : ∀ _q : Rank b,ℕ→ℕ) (hf : ∀ q,Surjective (f q)) :
    Surjective (@rewriteRecord b r f) := by
  intro P
  let g (q : Rank b) (i : ℕ) := (hf q i).choose
  have hg (q : Rank b) (i : ℕ) : f q (g q i)=i := (hf q i).choose_spec
  refine ⟨rewriteRecord g P,?_⟩
  rcases P with ⟨n,l⟩
  simp [rewriteRecord, List.map_map, Function.comp_def, hg]

theorem recordMatch_rewrite_left (f : ∀ _q : Rank b,ℕ→ℕ)
    {V W : ∀ _q : Before r,ℕ→ℕ→Prop} (h : ∀ q i j,V q i j ↔ W q (f q.1 i) j)
    (P Q : PlacementRecord r) :
    PlacementRecord.Match V P Q ↔ PlacementRecord.Match W (rewriteRecord f P) Q := by
  have h1 (p q : PlacementReference r) :
      PlacementReference.Match V p q ↔ PlacementReference.Match W (p.1,f p.1.1 p.2) q :=
    and_congr_right' (h p.1 p.2 q.2)
  rcases P with ⟨a,l⟩
  rcases Q with ⟨c,m⟩
  change (a=c ∧ List.Forall₂ (PlacementReference.Match V) l m) ↔
    (a=c ∧ List.Forall₂ (PlacementReference.Match W) (l.map fun p=>(p.1,f p.1.1 p.2)) m)
  rw [List.forall₂_map_left_iff]
  exact and_congr_right' ⟨fun h=>h.imp fun _ _ h=> (h1 _ _).mp h,
    fun h=>h.imp fun _ _ h=>(h1 _ _).mpr h⟩

theorem letterEq_rewrite_left (f : ∀ _q : Rank b,ℕ→ℕ) (hf : ∀ q,Surjective (f q))
    (x y : RawPlacementPresentation b) (r : Rank b) (i j : ℕ) :
    placementLetterEq (rewriteRaw f x) y r i j ↔ placementLetterEq x y r (f r i) j := by
  revert i j
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i j
    rw [placementLetterEq_unfold,placementLetterEq_unfold]
    have hm (P Q : PlacementRecord r) :
        PlacementRecord.Match (fun q=>placementLetterEq (rewriteRaw f x) y q.1) P Q ↔
        PlacementRecord.Match (fun q=>placementLetterEq x y q.1) (rewriteRecord f P) Q :=
      recordMatch_rewrite_left f (fun q=>ih q.1 q.2) _ _
    constructor
    · intro H
      constructor
      · intro P hp
        obtain ⟨P',rfl⟩ := rewriteRecord_surj f hf P
        obtain ⟨Q,hq,h⟩ := H.1 P' hp
        exact ⟨Q,hq,(hm _ _).mp h⟩
      · intro Q hq
        obtain ⟨P,hp,h⟩ := H.2 Q hq
        exact ⟨rewriteRecord f P,hp,(hm _ _).mp h⟩
    · intro H
      constructor
      · intro P hp
        obtain ⟨Q,hq,h⟩ := H.1 (rewriteRecord f P) hp
        exact ⟨Q,hq,(hm _ _).mpr h⟩
      · intro Q hq
        obtain ⟨P,hp,h⟩ := H.2 Q hq
        obtain ⟨P',rfl⟩ := rewriteRecord_surj f hf P
        exact ⟨P',hp,(hm _ _).mpr h⟩

theorem letterEq_rewrite_right (f : ∀ _q : Rank b,ℕ→ℕ) (hf : ∀ q,Surjective (f q))
    (x y : RawPlacementPresentation b) (r : Rank b) (i j : ℕ) :
    placementLetterEq x (rewriteRaw f y) r i j ↔ placementLetterEq x y r i (f r j) := by
  constructor
  · intro h
    exact letterEq_flip _ _ _ _ _
      ((letterEq_rewrite_left f hf y x r j i).mp (letterEq_flip _ _ _ _ _ h))
  · intro h
    exact letterEq_flip _ _ _ _ _
      ((letterEq_rewrite_left f hf y x r j i).mpr (letterEq_flip _ _ _ _ _ h))

theorem letterEq_rewrite_both (f g : ∀ _q : Rank b,ℕ→ℕ)
    (hf : ∀ q,Surjective (f q)) (hg : ∀ q,Surjective (g q))
    (x y : RawPlacementPresentation b) (r : Rank b) (i j : ℕ) :
    placementLetterEq (rewriteRaw f x) (rewriteRaw g y) r i j ↔
    placementLetterEq x y r (f r i) (g r j) :=
  (letterEq_rewrite_left f hf _ _ _ _ _).trans (letterEq_rewrite_right g hg _ _ _ _ _)

def repeatedRaw (x : RawPlacementPresentation b) : RawPlacementPresentation b :=
  rewriteRaw (fun _ i=>i.unpair.1) x

theorem dropRepeat_surj : Surjective (fun i : ℕ=>i.unpair.1) :=
  fun i=>⟨Nat.pair i 0,by simp⟩

theorem repeated_rosterLe (x y : RawPlacementPresentation b) (r : Rank b) :
    PlacementRosterLe (repeatedRaw x) (repeatedRaw y) r ↔ PlacementRosterLe x y r := by
  have h i j := letterEq_rewrite_both (fun _ (i : ℕ)=>i.unpair.1) (fun _ (i : ℕ)=>i.unpair.1)
    (fun _=>dropRepeat_surj) (fun _=>dropRepeat_surj) x y r i j
  constructor
  · intro H i
    obtain ⟨k,hk⟩ := dropRepeat_surj i
    obtain ⟨j,hj⟩ := H k
    exact ⟨j.unpair.1,hk ▸ (h k j).mp hj⟩
  · intro H i
    obtain ⟨j,hj⟩ := H i.unpair.1
    obtain ⟨k,hk⟩ := dropRepeat_surj j
    change k.unpair.1=j at hk
    exact ⟨k,(h i k).mpr (by simpa only [hk] using hj)⟩

theorem repeated_firstDifference (x y : RawPlacementPresentation b) (r : Rank b) :
    PlacementFirstDifference (repeatedRaw x) (repeatedRaw y) r ↔ PlacementFirstDifference x y r := by
  simp only [PlacementFirstDifference,repeated_rosterLe]

/-- Every actual letter in the input has arbitrarily large repeated raw slots. -/
theorem infinitelyMany_repeated_letter (x : RawPlacementPresentation b) (r : Rank b) (i : ℕ) :
    ( {j : ℕ | placementLetterEq (repeatedRaw x) x r j i} ).Infinite := by
  apply (Set.infinite_range_of_injective (f:=Nat.pair i) (fun n m h=>by
    simpa using congrArg (fun j : ℕ=>j.unpair.2) h)).mono
  rintro _ ⟨n,rfl⟩
  apply (letterEq_rewrite_left _ (fun _=>dropRepeat_surj) _ _ _ _ _).mpr
  simpa using letterEq_refl x r i

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.repeated_firstDifference
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.infinitelyMany_repeated_letter
