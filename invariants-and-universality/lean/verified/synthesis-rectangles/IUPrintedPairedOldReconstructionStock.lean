import IUPrintedPacketAnchorPreparationStock

universe u v w

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

/-- The separation depth can be chosen simultaneously for the old paths of
one mode, with no distinctness claim across different ladders. -/
theorem PrintedOldPathBank.ofDistinct {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) {I : Type v} [Finite I]
    (r : I→Rank a) (lim : ∀ i,IsSuccLimit (r i).1) (src tgt : I→ℕ→ℕ)
    (hSrc : ∀ i j, i≠j → r i=r j→src i≠src j)
    (hTgt : ∀ i j, i≠j → r i=r j→tgt i≠tgt j) :
    ∃ Q : PrintedOldPathBank.{u,v} S, ∃ e : I ≃ Q.index,
      (∀ i, Q.rank (e i)=r i) ∧ (∀ i,Q.source (e i)=src i) ∧
        (∀ i,Q.target (e i)=tgt i) := by
  have both : ∀ᶠ n : ℕ in atTop, ∀ i j, i≠j → r i=r j→
      prefixRead n (S.words (r i) n) (src i) ≠ prefixRead n (S.words (r i) n) (src j) ∧
      prefixRead n (S.words (r i) n) (tgt i) ≠ prefixRead n (S.words (r i) n) (tgt j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i≠j ∧ r i=r j
    · exact ((printedPaths_eventually_prefix_distinct (S.words (r i)) (hSrc i j h.1 h.2)).and
        (printedPaths_eventually_prefix_distinct (S.words (r i)) (hTgt i j h.1 h.2))).mono
          (fun _ H _ _=>H)
    · exact Filter.Eventually.of_forall (fun _ hi hr=>(h ⟨hi,hr⟩).elim)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp both
  let Q : PrintedOldPathBank.{u,v} S :=
    ⟨I,inferInstance,r,lim,src,tgt,N,
      fun i j h e=>(hN N le_rfl i j h e).1,
      fun i j h e=>(hN N le_rfl i j h e).2⟩
  exact ⟨Q,Equiv.refl I,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩

/-- Keep ranks and source paths literally unchanged after picking a center
in the open requirement; the target need agree only at the frozen prefixes. -/
def PrintedOldPathBank.retarget {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (Q : PrintedOldPathBank.{u,v} S) (tgt : Q.index→ℕ→ℕ)
    (h : ∀ i, prefixRead Q.separatedAt (S.words (Q.rank i) Q.separatedAt) (tgt i)=
      Q.tgt i Q.separatedAt) : PrintedOldPathBank.{u,v} S where
  index := Q.index
  finite := Q.finite
  rank := Q.rank
  lim := Q.lim
  source := Q.source
  target := tgt
  separatedAt := Q.separatedAt
  srcSeparated := Q.srcSeparated
  tgtSeparated i j hij hr := by
    rw [h i]
    have hj := h j
    change prefixRead Q.separatedAt (S.words (Q.rank j) Q.separatedAt) (tgt j)=
      prefixRead Q.separatedAt (S.words (Q.rank j) Q.separatedAt) (Q.target j) at hj
    rw [←hr] at hj
    rw [hj]
    exact Q.tgtSeparated i j hij hr

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathBank.ofDistinct
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathBank.retarget

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- A beyond-cutoff path continuation lands out of the three
constrained ranks. These are the literal raw source and target slots
on a named side, not formal path values to be filled later. -/
structure PrintedFreeRawRung {a : Ordinal.{u}} (k : Rank a) where
  side : Bool
  rank : Rank a
  source : ℕ
  target : ℕ
  guard : rank.1<k.1 ∨ k.1+2<rank.1

theorem PairWindowSpec.plainAbove {a : Ordinal.{u}} (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (h : k.1+2<r.1) : P.childAt k r s=.plain := by
  have hs : k.1<k.1+2 := by calc
    k.1 < k.1+1 := lt_add_one _
    _ < (k.1+1)+1 := lt_add_one _
    _ = k.1+2 := by rw [add_assoc]; norm_num
  have hs' : k.1+1<k.1+2 := by
    simpa only [add_assoc,one_add_one_eq_two] using (lt_add_one (k.1+1))
  unfold childAt
  rw [ite_eq_right (hs.trans h).ne.symm,ite_eq_right (hs'.trans h).ne.symm]
  exact ite_eq_right (fun e=>h.ne e.1.symm)

def PrintedFreeRawRung.packetFact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (d : PrintedFreeRawRung k) :
    PrintedLocalMatchCell a × ℕ × ℕ :=
  let p := pairRawParentKey P S k d.rank d.side d.source
  let slot := fun i => (actualPairRankPosition S P k d.rank d.side i).2
  if h : d.rank.1<k.1 then
    let e : (P.childAt k d.rank d.side).Digit≃ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k d.rank d.side h))
    (.prefixCell d.rank p,e (slot d.source),e (slot d.target))
  else
    let e : (P.childAt k d.rank d.side).Digit≃ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.plainAbove k d.rank d.side (d.guard.resolve_left h)))
    (.ordinary d.side d.rank p,e (slot d.source),e (slot d.target))

theorem PrintedFreeRawRung.legal_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (d : PrintedFreeRawRung k)
    (B : TypedPairFinitePackets a) :
    B.legalLocalGraph P k d.rank d.side (pairRawParentKey P S k d.rank d.side d.source)
      (actualPairRankPosition S P k d.rank d.side d.source).2
      (actualPairRankPosition S P k d.rank d.side d.target).2 ↔
      d.packetFact S P k∈B.facts := by
  unfold packetFact TypedPairFinitePackets.facts TypedPairFinitePackets.legalLocalGraph
  by_cases h : d.rank.1<k.1
  · rw [dite_eq_left h,dite_eq_left h]
    rfl
  rcases d.guard.resolve_left h with he
  have h₀ : k.1<k.1+2 := by
    have : k.1< (k.1+1)+1 := (lt_add_one _).trans (lt_add_one _)
    simpa only [add_assoc,one_add_one_eq_two] using this
  have h₁ : k.1+1<k.1+2 := by simpa only [add_assoc,one_add_one_eq_two] using (lt_add_one (k.1+1))
  have ⟨hn₀,hn₁,hn₂⟩ : d.rank≠k ∧ d.rank.1≠k.1+1 ∧
      ¬(d.rank.1=k.1+2 ∧ P.extra d.side=true) :=
    ⟨fun e=>(h₀.trans he).ne (congrArg Subtype.val e).symm,(h₁.trans he).ne.symm,
      fun e=>he.ne e.1.symm⟩
  rw [dite_eq_right h,dite_eq_right h,dite_eq_right hn₀,dite_eq_right hn₁,dite_eq_right hn₂]
  rfl


def PrintedFreeRungFactsAt {α : Type*} [DecidableEq α]
    (U : Finset (α × ℕ × ℕ)) (c : α) : Finset (ℕ × ℕ) :=
  (U.filter fun q=>q.1=c).image Prod.snd

theorem printedFreeRungFactsAt_iff {α : Type*} [DecidableEq α]
    (U : Finset (α × ℕ × ℕ)) (c : α) (i : ℕ×ℕ) :
    i∈PrintedFreeRungFactsAt U c ↔ (c,i)∈U := by
  unfold PrintedFreeRungFactsAt
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨d,u,v⟩,⟨h₁,rfl⟩,he⟩
    subst i
    exact h₁
  · exact fun h=>⟨(c,i),⟨h,rfl⟩,rfl⟩

/-- One batch of old-path continuations, in the actual ordinary cells
on either side or the jointly shared prefix cells. All old packet
facts stay. Compatibility is a graph condition on these finite
endpoint demands, not a whole-permutation extension assumption. -/
theorem TypedPairFinitePackets.installFreeRungBatch {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) (Q : List (PrintedFreeRawRung k))
    (A : Finset (PrintedLocalMatchCell a × ℕ × ℕ))
    (hA : ∀ d∈Q,d.packetFact S P k∈A)
    (hUniqueLeft : ∀ c i j l,
      (c,i,j)∈(B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ))) →
      (c,i,l)∈(B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ))) → j=l)
    (hUniqueRight : ∀ c i j l,
      (c,j,i)∈(B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ))) →
      (c,l,i)∈(B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ))) → j=l) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      (∀ d∈Q,C.legalLocalGraph P k d.rank d.side
        (pairRawParentKey P S k d.rank d.side d.source)
        (actualPairRankPosition S P k d.rank d.side d.source).2
        (actualPairRankPosition S P k d.rank d.side d.target).2) ∧
      C.facts=B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ)) := by
  let U := hB.toFinset ∪ A
  have hU (u : PrintedLocalMatchCell a × ℕ × ℕ) :
      u∈U ↔ u∈(B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ))) := by
    simp only [U,Finset.mem_union,Set.Finite.mem_toFinset,Set.mem_union,Finset.mem_coe]
  let f (c : PrintedLocalMatchCell a) : FiniteIndexMatching :=
    ⟨PrintedFreeRungFactsAt U c,
     fun i j l h₁ h₂=>hUniqueLeft c i j l ((hU _).mp ((printedFreeRungFactsAt_iff U c _).mp h₁))
      ((hU _).mp ((printedFreeRungFactsAt_iff U c _).mp h₂)),
     fun i j l h₁ h₂=>hUniqueRight c l i j ((hU _).mp ((printedFreeRungFactsAt_iff U c _).mp h₁))
      ((hU _).mp ((printedFreeRungFactsAt_iff U c _).mp h₂))⟩
  let C := TypedPairFinitePackets.ofCells f
  have hC (q : PrintedLocalMatchCell a × ℕ × ℕ) :
      q∈C.facts ↔ q∈B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ)) := by
    rcases q with ⟨c,i⟩
    change i∈((TypedPairFinitePackets.ofCells f).cell c).graph ↔ _
    rw [TypedPairFinitePackets.ofCells_read]
    exact (printedFreeRungFactsAt_iff U c i).trans (hU _)
  have hEq : C.facts=B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ)) := Set.ext hC
  have hf : C.facts.Finite := by rw [hEq]; exact hB.union A.finite_toSet
  refine ⟨C,?_,hf,?_,hEq⟩
  · intro c i hi
    exact (hC (c,i)).mpr (Or.inl hi)
  · intro d hd
    exact (d.legal_iff S P k C).mpr ((hC _).mpr (Or.inr (hA d hd)))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installFreeRungBatch

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

/-- The same physical child index is read in both copies of a
shared prefix row, irrespective of which side exposed it. -/
theorem positionedPlainChild {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (h : P.childAt k r s=.plain) (i : ℕ) :
    (Equiv.cast (congrArg PairChildSpec.Digit h) : (P.childAt k r s).Digit≃PairChildSpec.plain.Digit)
      (actualPairRankPosition S P k r s i).2 =
      PairChildSpec.plain.numbering ((scheduleNode S r).slot i) := by
  rw [actualPairRankPosition,NodeChart.pairPosition_slot]
  generalize P.childAt k r s = c at *
  subst c
  rfl

def PrintedFreeRawRung.plainCell {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) (d : PrintedFreeRawRung k) :
    PrintedLocalMatchCell a :=
  let p := printedNodePhysicalParent (scheduleNode S d.rank) d.source
  if d.rank.1<k.1 then .prefixCell d.rank p else .ordinary d.side d.rank p

set_option backward.isDefEq.respectTransparency false in
theorem PrintedFreeRawRung.packetFact_actual {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (d : PrintedFreeRawRung k) :
    d.packetFact S P k =
      (d.plainCell S k,
        PairChildSpec.plain.numbering ((scheduleNode S d.rank).slot d.source),
        PairChildSpec.plain.numbering ((scheduleNode S d.rank).slot d.target)) := by
  have hp : pairRawParentKey P S k d.rank d.side d.source =
      printedNodePhysicalParent (scheduleNode S d.rank) d.source := by
    rw [pairRawParentKey,actualPairRankPosition,NodeChart.pairPosition_parentSlot]
    rfl
  unfold packetFact plainCell
  by_cases h : d.rank.1<k.1
  · rw [dite_eq_left h,ite_eq_left h]
    let e : (P.childAt k d.rank d.side).Digit≃PairChildSpec.plain.Digit :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k d.rank d.side h))
    change (PrintedLocalMatchCell.prefixCell d.rank (pairRawParentKey P S k d.rank d.side d.source),
      e (actualPairRankPosition S P k d.rank d.side d.source).2,
      e (actualPairRankPosition S P k d.rank d.side d.target).2) = _
    exact Prod.ext (congrArg (PrintedLocalMatchCell.prefixCell d.rank) hp) (Prod.ext
      (positionedPlainChild S P k d.rank d.side (P.childAt_belowSplit k d.rank d.side h) d.source)
      (positionedPlainChild S P k d.rank d.side (P.childAt_belowSplit k d.rank d.side h) d.target))
  · rw [dite_eq_right h,ite_eq_right h]
    let e : (P.childAt k d.rank d.side).Digit≃PairChildSpec.plain.Digit :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.plainAbove k d.rank d.side (d.guard.resolve_left h)))
    change (PrintedLocalMatchCell.ordinary d.side d.rank (pairRawParentKey P S k d.rank d.side d.source),
      e (actualPairRankPosition S P k d.rank d.side d.source).2,
      e (actualPairRankPosition S P k d.rank d.side d.target).2) = _
    exact Prod.ext (congrArg (PrintedLocalMatchCell.ordinary d.side d.rank) hp) (Prod.ext
      (positionedPlainChild S P k d.rank d.side (P.plainAbove k d.rank d.side (d.guard.resolve_left h)) d.source)
      (positionedPlainChild S P k d.rank d.side (P.plainAbove k d.rank d.side (d.guard.resolve_left h)) d.target))

theorem PrintedFreeRawRung.plainCell_eq {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) (d e : PrintedFreeRawRung k)
    (h : d.plainCell S k=e.plainCell S k) :
    ∃ _g : d.rank=e.rank,
      (d.rank.1<k.1 ∨ d.side=e.side) ∧
      printedNodePhysicalParent (scheduleNode S d.rank) d.source =
        printedNodePhysicalParent (scheduleNode S e.rank) e.source := by
  unfold plainCell at h
  by_cases hd : d.rank.1<k.1
  · by_cases he : e.rank.1<k.1
    · rw [ite_eq_left hd,ite_eq_left he] at h
      obtain ⟨hr,hp⟩ := PrintedLocalMatchCell.prefixCell.inj h
      exact ⟨hr,Or.inl hd,hp⟩
    · rw [ite_eq_left hd,ite_eq_right he] at h
      exfalso
      let tag : PrintedLocalMatchCell a→Bool
        | .prefixCell _ _ => true
        | _ => false
      have hh := congrArg tag h
      simp [tag] at hh
  · by_cases he : e.rank.1<k.1
    · rw [ite_eq_right hd,ite_eq_left he] at h
      exfalso
      let tag : PrintedLocalMatchCell a→Bool
        | .prefixCell _ _ => true
        | _ => false
      have hh := congrArg tag h
      simp [tag] at hh
    · rw [ite_eq_right hd,ite_eq_right he] at h
      obtain ⟨hs,hr,hp⟩ := PrintedLocalMatchCell.ordinary.inj h
      exact ⟨hr,Or.inr hs,hp⟩

/-- For the continuing paths one only checks uniqueness on the raw
source and target vertices in each tree, and the already-placed
parent. The actual per-parent packet rows need no new compatibility
hypothesis. The unoccupied-cell condition is what the cutoff buys. -/
theorem TypedPairFinitePackets.installGeometricFreeRungs {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) (Q : List (PrintedFreeRawRung k))
    (hEmpty : ∀ d∈Q,(B.cell (d.plainCell S k)).graph=∅)
    (hTargetParent : ∀ d∈Q, ∀ e∈Q,d.plainCell S k=e.plainCell S k →
      printedNodePhysicalParent (scheduleNode S d.rank) d.target =
        printedNodePhysicalParent (scheduleNode S e.rank) e.target)
    (hLeft : ∀ d∈Q, ∀ e∈Q,d.rank=e.rank → (d.rank.1<k.1 ∨ d.side=e.side) →
      d.source=e.source → d.target=e.target)
    (hRight : ∀ d∈Q, ∀ e∈Q,d.rank=e.rank → (d.rank.1<k.1 ∨ d.side=e.side) →
      d.target=e.target → d.source=e.source) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      ∀ d∈Q,C.legalLocalGraph P k d.rank d.side
        (pairRawParentKey P S k d.rank d.side d.source)
        (actualPairRankPosition S P k d.rank d.side d.source).2
        (actualPairRankPosition S P k d.rank d.side d.target).2 := by
  let A := Q.toFinset.image (PrintedFreeRawRung.packetFact S P k)
  have hA (d : PrintedFreeRawRung k) (hd : d∈Q) : d.packetFact S P k∈A :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hd)
  have noOld {c : PrintedLocalMatchCell a} {i j l m : ℕ}
      (hOld : (c,i,j)∈B.facts) (hNew : (c,l,m)∈A) : False := by
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hNew
    have old : (i,j)∈(B.cell c).graph := hOld
    have hc : d.plainCell S k=c := by
      rw [d.packetFact_actual S P k] at he
      exact congrArg Prod.fst he
    rw [←hc,hEmpty d (List.mem_toFinset.mp hd)] at old
    exact Finset.notMem_empty _ old
  have hs (d e : PrintedFreeRawRung k) (hd : d∈Q) (he : e∈Q)
      (hCell : d.plainCell S k=e.plainCell S k)
      (hSource : PairChildSpec.plain.numbering ((scheduleNode S d.rank).slot d.source) =
        PairChildSpec.plain.numbering ((scheduleNode S e.rank).slot e.source)) :
      d.target=e.target := by
    obtain ⟨hr,hKind,hP⟩ := d.plainCell_eq S k e hCell
    have hs := PairChildSpec.plain.numbering.injective hSource
    rw [←hr] at hs hP
    exact hLeft d hd e he hr hKind (printedNode_inj_parent_and_slot _ _ _ hP hs)
  have ht (d e : PrintedFreeRawRung k) (hd : d∈Q) (he : e∈Q)
      (hCell : d.plainCell S k=e.plainCell S k)
      (hDest : PairChildSpec.plain.numbering ((scheduleNode S d.rank).slot d.target) =
        PairChildSpec.plain.numbering ((scheduleNode S e.rank).slot e.target)) :
      d.source=e.source := by
    obtain ⟨hr,hKind,_⟩ := d.plainCell_eq S k e hCell
    have hp := hTargetParent d hd e he hCell
    have ht := PairChildSpec.plain.numbering.injective hDest
    rw [←hr] at ht hp
    exact hRight d hd e he hr hKind (printedNode_inj_parent_and_slot _ _ _ hp ht)
  have forward (c : PrintedLocalMatchCell a) (i j l : ℕ)
      (h₁ : (c,i,j)∈B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ)))
      (h₂ : (c,i,l)∈B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ))) : j=l := by
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact (B.cell c).forward_unique _ _ _ h₁ h₂
    · exact (noOld h₁ h₂).elim
    · exact (noOld h₂ h₁).elim
    obtain ⟨d,hd,ed⟩ := Finset.mem_image.mp h₁
    obtain ⟨e,he,ee⟩ := Finset.mem_image.mp h₂
    rw [d.packetFact_actual S P k] at ed
    rw [e.packetFact_actual S P k] at ee
    have hc := (congrArg Prod.fst ed).trans (congrArg Prod.fst ee).symm
    have hsd := (congrArg (fun u=>u.2.1) ed).trans (congrArg (fun u=>u.2.1) ee).symm
    have htd := hs d e (List.mem_toFinset.mp hd) (List.mem_toFinset.mp he) hc hsd
    obtain ⟨hr,_,_⟩ := d.plainCell_eq S k e hc
    have hx := congrArg (fun u=>u.2.2) ed
    have hy := congrArg (fun u=>u.2.2) ee
    rw [hr,htd] at hx
    exact hx.symm.trans hy
  have backward (c : PrintedLocalMatchCell a) (i j l : ℕ)
      (h₁ : (c,j,i)∈B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ)))
      (h₂ : (c,l,i)∈B.facts ∪ (↑A : Set (PrintedLocalMatchCell a × ℕ × ℕ))) : j=l := by
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact (B.cell c).backward_unique _ _ _ h₁ h₂
    · exact (noOld h₁ h₂).elim
    · exact (noOld h₂ h₁).elim
    obtain ⟨d,hd,ed⟩ := Finset.mem_image.mp h₁
    obtain ⟨e,he,ee⟩ := Finset.mem_image.mp h₂
    rw [d.packetFact_actual S P k] at ed
    rw [e.packetFact_actual S P k] at ee
    have hc := (congrArg Prod.fst ed).trans (congrArg Prod.fst ee).symm
    have htd := (congrArg (fun u=>u.2.2) ed).trans (congrArg (fun u=>u.2.2) ee).symm
    have hsd := ht d e (List.mem_toFinset.mp hd) (List.mem_toFinset.mp he) hc htd
    obtain ⟨hr,_,_⟩ := d.plainCell_eq S k e hc
    have hx := congrArg (fun u=>u.2.1) ed
    have hy := congrArg (fun u=>u.2.1) ee
    rw [hr,hsd] at hx
    exact hx.symm.trans hy
  obtain ⟨C,hBC,hCF,hC,_⟩ := B.installFreeRungBatch S P k hB Q A hA forward backward
  exact ⟨C,hBC,hCF,hC⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installGeometricFreeRungs

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

namespace PrintedOldPathBank
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem forced_parent_functional (K : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : K.index→ℕ)
    (hSep : K.separatedAt≤lo) (old : Rank a→ℕ→ℕ→Prop)
    (hUnique : ∀ r i j j', old r i j → old r i j' → j=j')
    (hDisjoint : ∀ r i j i' j', K.forced lo top r i j → ¬old r i' j')
    (hBase : ∀ i n, lo=n+1 → old (K.rung i n) (K.src i n) (K.tgt i n))
    {r : Rank a} {i j i' j' : ℕ}
    (h₁ : K.forced lo top r i j) (h₂ : K.forced lo top r i' j')
    (hParent : printedNodePhysicalParent (scheduleNode S r) i =
      printedNodePhysicalParent (scheduleNode S r) i') :
    printedNodePhysicalParent (scheduleNode S r) j =
      printedNodePhysicalParent (scheduleNode S r) j' := by
  cases hp : (scheduleNode S r).parent with
  | none => exact printedNodePhysicalParent_none _ hp _ _
  | some p =>
      simp only [printedNodePhysicalParent, (scheduleNode S r).parentSlot_isParent hp] at hParent ⊢
      rcases K.forced_parentClosure lo top old hBase r i j h₁ p hp with u|u <;>
        rcases K.forced_parentClosure lo top old hBase r i' j' h₂ p hp with w|w
      · rw [hParent] at u
        exact K.forced_leftUnique lo top hSep u w
      · exact (hDisjoint _ _ _ _ _ u w).elim
      · exact (hDisjoint _ _ _ _ _ w u).elim
      · rw [hParent] at u
        exact hUnique _ _ _ _ u w

def pairForcedRungList (K : PrintedOldPathBank.{u,v} S) (k : Rank a) (side : Bool)
    (lo : ℕ) (top : K.index→ℕ)
    (safe : ∀ (r : Rank a) (i j : ℕ), K.forced lo top r i j → r.1 < k.1 ∨ k.1 + 2 < r.1) :
    List (PrintedFreeRawRung k) :=
  let U := (K.forced_finite lo top).toFinset
  U.attach.toList.map fun (x : ↑U) =>
    let h : K.forced lo top x.1.1 x.1.2.1 x.1.2.2 := by
      simpa only [U,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using x.2
    ⟨side,x.1.1,x.1.2.1,x.1.2.2,safe _ _ _ h⟩

theorem pairForcedRungList_mem (K : PrintedOldPathBank.{u,v} S) (k : Rank a) (side : Bool)
    (lo : ℕ) (top : K.index→ℕ)
    (safe : ∀ (r : Rank a) (i j : ℕ), K.forced lo top r i j → r.1 < k.1 ∨ k.1 + 2 < r.1)
    (d : PrintedFreeRawRung k) :
    d∈K.pairForcedRungList k side lo top safe ↔
      d.side=side ∧ K.forced lo top d.rank d.source d.target := by
  let U := (K.forced_finite lo top).toFinset
  constructor
  · intro h
    unfold pairForcedRungList at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    refine ⟨rfl,?_⟩
    simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using q.2
  · rintro ⟨hs,hF⟩
    let q : ↑U := ⟨(d.rank,d.source,d.target),by simpa only [U,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hF⟩
    unfold pairForcedRungList
    apply List.mem_map.mpr
    refine ⟨q,Finset.mem_toList.mpr (Finset.mem_attach _ _),?_⟩
    cases d
    simp_all [q]


theorem installPairForcedRungs (K : PrintedOldPathBank.{u,v} S)
    (P : PairWindowSpec) (k : Rank a) (side : Bool)
    (lo : ℕ) (top : K.index→ℕ)
    (safe : ∀ (r : Rank a) (i j : ℕ), K.forced lo top r i j → r.1 < k.1 ∨ k.1 + 2 < r.1)
    (hSep : K.separatedAt≤lo)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (old : Rank a→ℕ→ℕ→Prop)
    (hUnique : ∀ r i j j', old r i j → old r i j' → j=j')
    (hDisjoint : ∀ r i j i' j', K.forced lo top r i j → ¬old r i' j')
    (hBase : ∀ i n, lo=n+1 → old (K.rung i n) (K.src i n) (K.tgt i n))
    (hEmpty : ∀ r i j (h : K.forced lo top r i j),
      (B.cell ((⟨side,r,i,j,safe _ _ _ h⟩ : PrintedFreeRawRung k).plainCell S k)).graph=∅) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      ∀ r i j,K.forced lo top r i j →
        C.legalLocalGraph P k r side (pairRawParentKey P S k r side i)
          (actualPairRankPosition S P k r side i).2
          (actualPairRankPosition S P k r side j).2 := by
  let Q := K.pairForcedRungList k side lo top safe
  have mem := K.pairForcedRungList_mem k side lo top safe
  have empty : ∀ d∈Q,(B.cell (d.plainCell S k)).graph=∅ := by
    intro d hd
    obtain ⟨hs,hF⟩ := (mem d).mp hd
    cases d
    cases hs
    exact hEmpty _ _ _ hF
  have parent : ∀ d∈Q, ∀ e∈Q,d.plainCell S k=e.plainCell S k →
      printedNodePhysicalParent (scheduleNode S d.rank) d.target =
        printedNodePhysicalParent (scheduleNode S e.rank) e.target := by
    intro d hd e he hCell
    obtain ⟨hr,_,hp⟩ := d.plainCell_eq S k e hCell
    have h₁ := ((mem d).mp hd).2
    have h₂ := ((mem e).mp he).2
    rw [←hr] at h₂ hp ⊢
    exact K.forced_parent_functional lo top hSep old hUnique hDisjoint hBase h₁ h₂ hp
  have forward : ∀ d∈Q, ∀ e∈Q,d.rank=e.rank → (d.rank.1<k.1 ∨ d.side=e.side) →
      d.source=e.source → d.target=e.target := by
    intro d hd e he hr _ hi
    have h₁ := ((mem d).mp hd).2
    have h₂ := ((mem e).mp he).2
    rw [hr,hi] at h₁
    exact K.forced_leftUnique lo top hSep h₁ h₂
  have backward : ∀ d∈Q, ∀ e∈Q,d.rank=e.rank → (d.rank.1<k.1 ∨ d.side=e.side) →
      d.target=e.target → d.source=e.source := by
    intro d hd e he hr _ hi
    have h₁ := ((mem d).mp hd).2
    have h₂ := ((mem e).mp he).2
    rw [hr,hi] at h₁
    exact K.forced_rightUnique lo top hSep h₁ h₂
  obtain ⟨C,hC,hCF,hAll⟩ := B.installGeometricFreeRungs S P k hB Q empty parent forward backward
  refine ⟨C,hC,hCF,?_⟩
  intro r i j h
  let d : PrintedFreeRawRung k := ⟨side,r,i,j,safe _ _ _ h⟩
  exact hAll d ((mem d).2 ⟨rfl,h⟩)

end PrintedOldPathBank
end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathBank.installPairForcedRungs

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def PrintedLocalMatchCell.explicitRank {a : Ordinal.{u}} : PrintedLocalMatchCell a→Option (Rank a)
  | .prefixCell r _ => some r
  | .ordinary _ r _ => some r
  | _ => none

def TypedPairFinitePackets.occupiedOrdinals {a : Ordinal.{u}} (B : TypedPairFinitePackets a) :
    Set Ordinal.{u} :=
  {q | ∃ d∈B.facts, ∃ r : Rank a, d.1.explicitRank=some r ∧ r.1=q}

theorem TypedPairFinitePackets.occupiedOrdinals_finite {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) : B.occupiedOrdinals.Finite := by
  refine (hB.image (fun d=>(d.1.explicitRank.map Subtype.val).getD 0)).subset ?_
  rintro q ⟨d,hd,r,hr,rfl⟩
  refine ⟨d,hd,?_⟩
  change (d.1.explicitRank.map Subtype.val).getD 0=r.1
  rw [hr]
  rfl

theorem PrintedFreeRawRung.cell_explicit_rank {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) (d : PrintedFreeRawRung k) :
    (d.plainCell S k).explicitRank=some d.rank := by
  unfold plainCell
  split_ifs <;> rfl

theorem TypedPairFinitePackets.freeRung_cell_empty {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (k : Rank a) (B : TypedPairFinitePackets a) (d : PrintedFreeRawRung k)
    (h : d.rank.1∉B.occupiedOrdinals) :
    (B.cell (d.plainCell S k)).graph=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ij hi
  apply h
  exact ⟨(d.plainCell S k,ij),hi,d.rank,d.cell_explicit_rank S k,rfl⟩

theorem printedFreeOrdinalRung_guard (r k : Ordinal.{u})
    (h₀ : r≠k) (h₁ : r≠k+1) (h₂ : r≠k+2) : r<k ∨ k+2<r := by
  by_cases he : r<k
  · exact Or.inl he
  apply Or.inr
  have h : k<r := lt_of_le_of_ne (le_of_not_gt he) h₀.symm
  have h' : k+1<r := lt_of_le_of_ne (Order.succ_le_of_lt h) h₁.symm
  have h'' : k+2≤r := by
    simpa only [Order.succ_eq_add_one,add_assoc,one_add_one_eq_two] using (Order.succ_le_of_lt h')
  exact lt_of_le_of_ne h'' h₂.symm

/-- Once the printed old-path cutoff has been passed, no occupied
ordinary cell can block a forced continuation. Only the already
frozen parent position is needed at the first continued rung. -/
theorem PrintedOldPathBank.installPairRungsBeyondOccupied {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (K : PrintedOldPathBank.{u,v} S)
    (P : PairWindowSpec) (k : Rank a) (side : Bool)
    (lo : ℕ) (top : K.index→ℕ) (hSep : K.separatedAt≤lo)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (old : Rank a→ℕ→ℕ→Prop)
    (hUnique : ∀ r i j j', old r i j → old r i j' → j=j')
    (hDisjoint : ∀ r i j i' j', K.forced lo top r i j → ¬old r i' j')
    (hBase : ∀ i n, lo=n+1 → old (K.rung i n) (K.src i n) (K.tgt i n))
    (hAway : ∀ (r : Rank a) (i j : ℕ), K.forced lo top r i j →
      r.1∉B.occupiedOrdinals ∧ r.1≠k.1 ∧ r.1≠k.1+1 ∧ r.1≠k.1+2) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      ∀ r i j,K.forced lo top r i j →
        C.legalLocalGraph P k r side (pairRawParentKey P S k r side i)
          (actualPairRankPosition S P k r side i).2
          (actualPairRankPosition S P k r side j).2 := by
  have safe (r : Rank a) (i j : ℕ) (h : K.forced lo top r i j) : r.1<k.1 ∨ k.1+2<r.1 :=
    printedFreeOrdinalRung_guard _ _ (hAway r i j h).2.1 (hAway r i j h).2.2.1 (hAway r i j h).2.2.2
  exact K.installPairForcedRungs P k side lo top safe hSep B hB old hUnique hDisjoint hBase
    (fun r i j h => B.freeRung_cell_empty S k ⟨side,r,i,j,safe _ _ _ h⟩ (hAway r i j h).1)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathBank.installPairRungsBeyondOccupied

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

def printedOldPathModeSide (m : Option Bool) : Bool := m.getD false

def PrintedFreeRawRung.mode {a : Ordinal.{u}} {k : Rank a} (d : PrintedFreeRawRung k) : Option Bool :=
  if d.rank.1<k.1 then none else some d.side

/-- The common tree bank and the two side-specific tree banks may be
installed at once, even when two side banks use exactly the same
ordinal rungs. Their finite graph cells are distinct. The previously
frozen parent is the only extra requirement at a first continued rung. -/
theorem printedInstallAllOldPathModes {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ)
    (top : ∀ m, (K m).index→ℕ)
    (hSep : ∀ m,(K m).separatedAt≤lo)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (old : Option Bool→Rank a→ℕ→ℕ→Prop)
    (hOld : ∀ m r i j,old m r i j→B.stableVertex P S k r (printedOldPathModeSide m) i j)
    (hBase : ∀ m i n, lo=n+1 → old m ((K m).rung i n) ((K m).src i n) ((K m).tgt i n))
    (reg : ∀ (m : Option Bool) (r : Rank a) (i j : ℕ), (K m).forced lo (top m) r i j →
      r.1∉B.occupiedOrdinals ∧ (if m=none then r.1<k.1 else k.1+2<r.1))
    (hAway : ∀ m (r : Rank a) i j i' j', (K m).forced lo (top m) r i j → ¬old m r i' j') :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      ∀ m r i j,(K m).forced lo (top m) r i j →
        C.stableVertex P S k r (printedOldPathModeSide m) i j := by
  let side := printedOldPathModeSide
  have safe (m : Option Bool) (r : Rank a) (i j : ℕ) (h : (K m).forced lo (top m) r i j) :
      r.1<k.1 ∨ k.1+2<r.1 := by
    cases m with
    | none => exact Or.inl (by simpa only [ite_true] using (reg none r i j h).2)
    | some b => exact Or.inr (by simpa only [Option.some_ne_none,ite_false] using (reg (some b) r i j h).2)
  let Ls (m : Option Bool) := (K m).pairForcedRungList k (side m) lo (top m) (safe m)
  let Q := Ls none ++ Ls (some false) ++ Ls (some true)
  have cover (d : PrintedFreeRawRung k) :
      d∈Q ↔ ∃ m, d.side=side m ∧ (K m).forced lo (top m) d.rank d.source d.target := by
    constructor
    · intro hd
      simp only [Q,List.mem_append] at hd
      rcases hd with (hd|hd)|hd
      · exact ⟨none,((K none).pairForcedRungList_mem k _ lo (top none) _ d).mp hd⟩
      · exact ⟨some false,((K (some false)).pairForcedRungList_mem k _ lo (top (some false)) _ d).mp hd⟩
      · exact ⟨some true,((K (some true)).pairForcedRungList_mem k _ lo (top (some true)) _ d).mp hd⟩
    · rintro ⟨m,hm,hF⟩
      have h := ((K m).pairForcedRungList_mem k _ lo (top m) (safe m) d).2 ⟨hm,hF⟩
      change d∈Ls m at h
      cases m with
      | none => exact List.mem_append_left _ (List.mem_append_left _ h)
      | some b =>
        cases b with
        | false => exact List.mem_append_left _ (List.mem_append_right _ h)
        | true => exact List.mem_append_right _ h
  have mode (d : PrintedFreeRawRung k) (m : Option Bool) (hd : d.side=side m)
      (h : (K m).forced lo (top m) d.rank d.source d.target) :
      d.mode=m := by
    cases m with
    | none =>
      have hh : d.rank.1<k.1 := by simpa only [ite_true] using (reg none _ _ _ h).2
      simp [PrintedFreeRawRung.mode,hh]
    | some b =>
      have hh : k.1+2<d.rank.1 := by
        simpa only [Option.some_ne_none,ite_false] using (reg (some b) _ _ _ h).2
      have he : ¬d.rank.1<k.1 :=
        not_lt_of_ge ((le_self_add (a:=k.1) (b:=2)).trans hh.le)
      simpa [PrintedFreeRawRung.mode,side,printedOldPathModeSide,he] using congrArg some hd
  have modeEq (d e : PrintedFreeRawRung k) (hr : d.rank=e.rank) (hs : d.rank.1<k.1 ∨ d.side=e.side) :
      d.mode=e.mode := by
    rcases hs with h|h
    · simp [PrintedFreeRawRung.mode,h,←hr]
    · simp [PrintedFreeRawRung.mode,hr,h]
  have hUnique m r i j j' (h₁ : old m r i j) (h₂ : old m r i j') : j=j' :=
    ((hOld m r i j h₁) B (fun _=>Finset.Subset.refl _)).symm.trans
      ((hOld m r i j' h₂) B (fun _=>Finset.Subset.refl _))
  have empty : ∀ d∈Q,(B.cell (d.plainCell S k)).graph=∅ := by
    intro d hd
    obtain ⟨m,_,h⟩ := (cover d).1 hd
    exact B.freeRung_cell_empty S k d (reg m _ _ _ h).1
  have agree (d e : PrintedFreeRawRung k) (hd : d∈Q) (he : e∈Q) (hr : d.rank=e.rank)
      (hs : d.rank.1<k.1 ∨ d.side=e.side) :
      ∃ m, (K m).forced lo (top m) d.rank d.source d.target ∧
        (K m).forced lo (top m) e.rank e.source e.target := by
    obtain ⟨m,hm,h⟩ := (cover d).1 hd
    obtain ⟨n,hn,h'⟩ := (cover e).1 he
    have H : m=n := (mode d m hm h).symm.trans ((modeEq d e hr hs).trans (mode e n hn h'))
    subst n
    exact ⟨m,h,h'⟩
  have parent : ∀ d∈Q, ∀ e∈Q,d.plainCell S k=e.plainCell S k →
      printedNodePhysicalParent (scheduleNode S d.rank) d.target =
        printedNodePhysicalParent (scheduleNode S e.rank) e.target := by
    intro d hd e he hCell
    obtain ⟨hr,hs,hp⟩ := d.plainCell_eq S k e hCell
    obtain ⟨m,h₁,h₂⟩ := agree d e hd he hr hs
    rw [←hr] at h₂ hp ⊢
    exact (K m).forced_parent_functional lo (top m) (hSep m) (old m)
      (hUnique m) (hAway m) (hBase m) h₁ h₂ hp
  have fst : ∀ d∈Q, ∀ e∈Q,d.rank=e.rank → (d.rank.1<k.1 ∨ d.side=e.side) →
      d.source=e.source → d.target=e.target := by
    intro d hd e he hr hs hi
    obtain ⟨m,h₁,h₂⟩ := agree d e hd he hr hs
    rw [hr,hi] at h₁
    exact (K m).forced_leftUnique lo (top m) (hSep m) h₁ h₂
  have snd : ∀ d∈Q, ∀ e∈Q,d.rank=e.rank → (d.rank.1<k.1 ∨ d.side=e.side) →
      d.target=e.target → d.source=e.source := by
    intro d hd e he hr hs hi
    obtain ⟨m,h₁,h₂⟩ := agree d e hd he hr hs
    rw [hr,hi] at h₁
    exact (K m).forced_rightUnique lo (top m) (hSep m) h₁ h₂
  obtain ⟨C,hC,hCF,hAll⟩ := B.installGeometricFreeRungs S P k hB Q empty parent fst snd
  refine ⟨C,hC,hCF,?_⟩
  intro m r
  induction r using (InvImage.wf (fun r : Rank a=>r.1) wellFounded_lt).induction with
  | h r ih =>
    intro i j h
    let d : PrintedFreeRawRung k := ⟨side m,r,i,j,safe m r i j h⟩
    have hd : d∈Q := (cover d).2 ⟨m,rfl,h⟩
    apply C.stableVertex_of_local P S k r (side m) i j _ (hAll d hd)
    intro p hp
    rcases (K m).forced_parentClosure lo (top m) (old m) (hBase m) r i j h p hp with hp'|hp'
    · exact ih p.rank.1 p.rank.2 _ _ hp'
    · exact B.stableVertex_mono C hC P S k _ (side m) _ _ (hOld _ _ _ _ hp')

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedInstallAllOldPathModes

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

def printedOldPathFrozenAll {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ) :
    Set Ordinal.{u} :=
  {r | ∃ m i n,n<lo ∧ ((K m).rung i n).1=r}

theorem printedOldPath_noOverlapAfterCommonCut {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ)
    (top : ∀ m,(K m).index→ℕ) (m : Option Bool) (r : Rank a) (i j : ℕ)
    (h : (K m).forced lo (top m) r i j) :
    r.1∉printedOldPathFrozenAll K lo := by
  obtain ⟨w,n,hn,_,hNode,_,_⟩ := h
  rintro ⟨m',w',n',hn',hNode'⟩
  have e := (congrArg Subtype.val hNode).trans hNode'.symm
  have he := S.disjoint ((K m).rank w) ((K m').rank w') ((K m).lim w) ((K m').lim w') n n' e
  exact (not_lt_of_ge hn) (he.2.symm ▸ hn')

/-- A single cutoff and a single finite replacement packet accommodate
every old branch, keeping the common tree and the two private trees
separate only where that is geometrically necessary. -/
theorem printedChooseAllOldPathModesCutoff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (P : PairWindowSpec) (k : Rank a)
    (K : Option Bool→PrintedOldPathBank.{u,v} S)
    (modeLimit : ∀ m i, if m=none then ((K m).rank i).1≤k.1 else k.1<((K m).rank i).1)
    (F : Set Ordinal.{u}) (hF : F.Finite) :
    ∃ lo, (∀ m,(K m).separatedAt≤lo) ∧
      ∀ (top : ∀ m,(K m).index→ℕ) (B : TypedPairFinitePackets a) (_hB : B.facts.Finite)
        (old : Option Bool→Rank a→ℕ→ℕ→Prop),
        B.occupiedOrdinals ⊆ F ∪ printedOldPathFrozenAll K lo →
        (∀ m r i j,old m r i j → r.1∈F ∪ printedOldPathFrozenAll K lo) →
        (∀ m r i j,old m r i j → B.stableVertex P S k r (printedOldPathModeSide m) i j) →
        (∀ m i n, lo=n+1 → old m ((K m).rung i n) ((K m).src i n) ((K m).tgt i n)) →
        ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
          ∀ m r i j,(K m).forced lo (top m) r i j →
            C.stableVertex P S k r (printedOldPathModeSide m) i j := by
  have choose (m : Option Bool) :
      ∃ N, (K m).separatedAt≤N ∧ ∀ n≥N,
        (∀ i q, q∈F → ((K m).rung i n).1≠q) ∧
        ∀ i, if m=none then ((K m).rung i n).1<k.1 else k.1+2<((K m).rung i n).1 := by
    let _ : Finite (K m).index := (K m).finite
    obtain ⟨N,hN⟩ := printedOldPath_freeze_geometry S hc gap (K m).rank (K m).lim (K m).source F hF k
      (fun _ _=>False) (fun _ _ h=>False.elim h)
    refine ⟨max N (K m).separatedAt,le_max_right _ _,?_⟩
    intro n hn
    have H := hN n ((le_max_left N (K m).separatedAt).trans hn)
    refine ⟨fun i q h =>(H.2.1 i q h).1,fun i=>?_⟩
    by_cases he : m=none
    · rw [ite_eq_left he]
      have hm : ((K m).rank i).1≤k.1 := by simpa only [he,ite_true] using modeLimit m i
      exact ((scheduleLadder L ((K m).rank i) ((K m).lim i) n).2).trans_le hm
    · rw [ite_eq_right he]
      have hm : k.1<((K m).rank i).1 := by simpa only [he,ite_false] using modeLimit m i
      exact H.2.2.1 i hm
  choose N hNS hN using choose
  let lo := max (N none) (max (N (some false)) (N (some true)))
  have hb (m : Option Bool) : N m≤lo := by
    cases m with
    | none => exact le_max_left _ _
    | some b =>
      cases b with
      | false => exact (le_max_left _ _).trans (le_max_right _ _)
      | true => exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨lo,fun m=>(hNS m).trans (hb m),?_⟩
  intro top B hB old hOcc hOld hStable hBase
  have mem (m : Option Bool) (r : Rank a) (i j : ℕ) (h : (K m).forced lo (top m) r i j) :
      r.1∉F ∧ (if m=none then r.1<k.1 else k.1+2<r.1) := by
    obtain ⟨w,n,hn,_,rfl,_,_⟩ := h
    have H := hN m n ((hb m).trans hn)
    exact ⟨fun h=>H.1 w _ h rfl,H.2 w⟩
  have avoid m r i j (h : (K m).forced lo (top m) r i j) :
      r.1∉F ∪ printedOldPathFrozenAll K lo :=
    fun g=>g.elim (mem m r i j h).1 (printedOldPath_noOverlapAfterCommonCut K lo top m r i j h)
  exact printedInstallAllOldPathModes S P k K lo top (fun m=>(hNS m).trans (hb m))
    B hB old hStable hBase
    (fun m r i j h =>⟨fun g=>avoid m r i j h (hOcc g),(mem m r i j h).2⟩)
    (fun m r i j s t h h' =>avoid m r i j h (hOld m r s t h'))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedChooseAllOldPathModesCutoff


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

structure PrintedOldPathJointCut {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (k : Rank a) (K : Option Bool→PrintedOldPathBank.{u,v} S)
    (F : Set Ordinal.{u}) where
  depth : ℕ
  separated : ∀ m,(K m).separatedAt<depth
  safe : ∀ m i n, depth≤n →
    (if m=none then ((K m).rung i n).1<k.1 else k.1+2<((K m).rung i n).1)
  independent : ∀ m i n,depth≤n→∀ q∈F,
    ((K m).rung i n).1≠q ∧ ((K m).rung i n).1≠q+1 ∧ ((K m).rung i n).1+1≠q

/-- Choose the geometric cutoff before the dense-center target is known.
It controls both successor adjacencies, not only rank occupancy. -/
theorem printedOldPath_exists_jointCut {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (K : Option Bool→PrintedOldPathBank.{u,v} S)
    (hMode : ∀ m i, if m=none then ((K m).rank i).1≤k.1 else k.1<((K m).rank i).1)
    (F : Set Ordinal.{u}) (hF : F.Finite) :
    Nonempty (PrintedOldPathJointCut k K F) := by
  have choose (m : Option Bool) :
      ∃ N, ∀ n≥N,
        (∀ i q, q∈F →
          ((K m).rung i n).1≠q ∧ ((K m).rung i n).1≠q+1 ∧ ((K m).rung i n).1+1≠q) ∧
        ∀ i, if m=none then ((K m).rung i n).1<k.1 else k.1+2<((K m).rung i n).1 := by
    let _ : Finite (K m).index := (K m).finite
    obtain ⟨N,hN⟩ := printedOldPath_freeze_geometry S hc gap (K m).rank (K m).lim (K m).source F hF k
      (fun _ _=>False) (fun _ _ h=>h.elim)
    refine ⟨N,fun n hn=>⟨(hN n hn).2.1,fun i=>?_⟩⟩
    by_cases h : m=none
    · rw [ite_eq_left h]
      have hm := hMode m i
      rw [ite_eq_left h] at hm
      exact (scheduleLadder L ((K m).rank i) ((K m).lim i) n).2.trans_le hm
    · rw [ite_eq_right h]
      have hm := hMode m i
      rw [ite_eq_right h] at hm
      exact (hN n hn).2.2.1 i hm
  choose N hN using choose
  let bound (m : Option Bool) := max (N m) ((K m).separatedAt+1)
  let depth := max (bound none) (max (bound (some false)) (bound (some true)))
  have all (m : Option Bool) : bound m≤depth := by
    cases m with
    | none => exact le_max_left _ _
    | some b =>
      cases b with
      | false => exact (le_max_left _ _).trans (le_max_right _ _)
      | true => exact (le_max_right _ _).trans (le_max_right _ _)
  have threshold (m : Option Bool) : N m≤depth := (le_max_left _ _).trans (all m)
  exact ⟨⟨depth,fun m=>Nat.lt_of_succ_le ((le_max_right _ _).trans (all m)),
    fun m i n h=>(hN m n ((threshold m).trans h)).2 i,
    fun m i n h q hq=>(hN m n ((threshold m).trans h)).1 i q hq⟩⟩

namespace PrintedOldPathJointCut
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {K : Option Bool→PrintedOldPathBank.{u,v} S}
    {F : Set Ordinal.{u}}

def retarget (D : PrintedOldPathJointCut k K F) (new : ∀ m,(K m).index→ℕ→ℕ)
    (fixed : ∀ m i n,n<D.depth →
      prefixRead n (S.words ((K m).rank i) n) (new m i)=(K m).tgt i n) :
    Option Bool→PrintedOldPathBank.{u,v} S :=
  fun m=>(K m).retarget (new m) (fun i=>fixed m i _ (D.separated m))

/-- The depth separates old prefixes from the later dense-center rungs.
The retargeted bank reuses exactly the frozen boundary at depth minus one. -/
theorem installRetarget (D : PrintedOldPathJointCut k K F) (new : ∀ m,(K m).index→ℕ→ℕ)
    (fixed : ∀ m i n,n<D.depth →
      prefixRead n (S.words ((K m).rank i) n) (new m i)=(K m).tgt i n)
    (top : ∀ m,(K m).index→ℕ)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (old : Option Bool→Rank a→ℕ→ℕ→Prop)
    (hOcc : B.occupiedOrdinals ⊆ F ∪ printedOldPathFrozenAll K D.depth)
    (hOld : ∀ m r i j,old m r i j → r.1∈F ∪ printedOldPathFrozenAll K D.depth)
    (hStable : ∀ m r i j,old m r i j→B.stableVertex P S k r (printedOldPathModeSide m) i j)
    (hBase : ∀ m i n,D.depth=n+1→ old m ((K m).rung i n) ((K m).src i n) ((K m).tgt i n)) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧
      ∀ m r i j,(D.retarget new fixed m).forced D.depth (top m) r i j →
        C.stableVertex P S k r (printedOldPathModeSide m) i j := by
  let K' := D.retarget new fixed
  have base : ∀ m i n,D.depth=n+1→ old m ((K' m).rung i n) ((K' m).src i n) ((K' m).tgt i n) := by
    intro m i n hd
    change old m ((K m).rung i n) ((K m).src i n)
      (prefixRead n (S.words ((K m).rank i) n) (new m i))
    rw [fixed m i n (by omega)]
    exact hBase m i n hd
  have disjoint (m : Option Bool) (r : Rank a) (i j : ℕ)
      (h : (K' m).forced D.depth (top m) r i j) :
      r.1∉F ∪ printedOldPathFrozenAll K D.depth := by
    rintro (hR|hR)
    · obtain ⟨w,n,hn,_,rfl,_,_⟩ := h
      exact (D.independent m w n hn _ hR).1 rfl
    · exact (printedOldPath_noOverlapAfterCommonCut K' D.depth top m r i j h) hR
  exact printedInstallAllOldPathModes S P k K' D.depth top (fun m=>(D.separated m).le)
    B hB old hStable base
    (fun m r i j h=>⟨fun hb=>disjoint m r i j h (hOcc hb),by
      obtain ⟨w,n,hn,_,rfl,_,_⟩ := h
      exact D.safe m w n hn⟩)
    (fun m r i j u v h h' =>disjoint m r i j h (hOld m r u v h'))

end PrintedOldPathJointCut

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOldPath_exists_jointCut
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathJointCut.installRetarget


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem PrintedFiniteSiblingClosure.closeFiniteWithin {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (H : PrintedFiniteSiblingClosure a)
    (Q : List (PrintedRawPairSource (a:=a))) (Y : Set (PrintedRawPairSource (a:=a)))
    (hQ : ∀ d∈Q,d∈Y)
    (hS : ∀ d∈Y, ∀ e,H.links d e → e∈Y)
    (hY : ∀ d∈Y,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      ⟨d.side,p.rank.1,p.parent d.index⟩∈Y) :
    ∃ R : Finset (PrintedRawPairSource (a:=a)),
      (∀ d∈Q,d∈R) ∧ (∀ d∈R,d∈Y) ∧
      (∀ d∈R,∀ e,H.links d e→e∈R) ∧
      (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈R) := by
  obtain ⟨T,hT,hOwn,hAnc⟩ := H.closeFinite S Q
  let R := T.filter fun d=>d∈Y
  refine ⟨R,fun d hd=>Finset.mem_filter.mpr ⟨hT d hd,hQ d hd⟩,
    fun d hd=>(Finset.mem_filter.mp hd).2,?_,?_⟩
  · intro d hd e he
    obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hOwn d ht e he,hS d hm e he⟩
  · intro d hd p hp
    obtain ⟨ht,hm⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hAnc d ht p hp,hY d hm p hp⟩

theorem printedOldPathFrozenAll_parent_closed {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ)
    (r : Rank a) (hr : r.1∈printedOldPathFrozenAll K lo)
    (p : ParentSpec r) (hp : (scheduleNode S r).parent=some p) :
    p.rank.1.1∈printedOldPathFrozenAll K lo := by
  obtain ⟨m,i,n,hn,he⟩ := hr
  have hR : (K m).rung i n=r := Subtype.ext he
  subst r
  cases n with
  | zero =>
    let o : Occurrence L ((K m).rung i 0) := ⟨(K m).rank i,(K m).lim i,0,rfl⟩
    have e : (scheduleNode S ((K m).rung i 0)).parent=none := by
      rw [scheduleNode_occurrence S o]
      rfl
    rw [e] at hp
    cases hp
  | succ n =>
    obtain ⟨e,_,_⟩ := (K m).parent_step i n p hp
    exact ⟨m,i,n,lt_trans (Nat.lt_succ_self _) hn,(congrArg Subtype.val e).symm⟩

/-- Source prefixes of all old physical branch classes, on their canonical
side; ordinary matched vertices may be included separately. -/
def printedOldPathSourcePrefixes {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ) :
    Finset (PrintedRawPairSource (a:=a)) :=
  let _ (m : Option Bool) : Finite (K m).index := (K m).finite
  let f : (Σ m : Option Bool, (K m).index × Fin lo) → PrintedRawPairSource (a:=a) :=
    fun p=>⟨printedOldPathModeSide p.1,(K p.1).rung p.2.1 p.2.2,(K p.1).src p.2.1 p.2.2⟩
  (Set.finite_range f).toFinset

theorem printedOldPathSourcePrefixes_mem {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ)
    (d : PrintedRawPairSource (a:=a)) :
    d∈printedOldPathSourcePrefixes K lo ↔
      ∃ m i n,n<lo ∧ d=⟨printedOldPathModeSide m,(K m).rung i n,(K m).src i n⟩ := by
  unfold printedOldPathSourcePrefixes
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨m,i,n⟩,rfl⟩
    exact ⟨m,i,n.1,n.2,rfl⟩
  · rintro ⟨m,i,n,hn,rfl⟩
    exact ⟨⟨m,i,⟨n,hn⟩⟩,rfl⟩

/-- The needed old-prefix closure adds no other ordinal ranks. This is the
physical reason the later replay is fresh, including relative to siblings. -/
theorem printedCloseOldPathSourcePrefixes {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ)
    (A : Finset (PrintedRawPairSource (a:=a)))
    (hOwnA : ∀ d∈A,∀ e,d.SameOwner S P k e → e∈A)
    (hSingA : ∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e → e∈A)
    (hA : ∀ d∈A,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      ⟨d.side,p.rank.1,p.parent d.index⟩∈A) :
    ∃ R : Finset (PrintedRawPairSource (a:=a)),
      A ∪ printedOldPathSourcePrefixes K lo ⊆ R ∧
      (∀ d∈R,d∈A ∨ d.rank.1∈printedOldPathFrozenAll K lo) ∧
      (∀ d∈R,∀ e,d.SameOwner S P k e → e∈R) ∧
      (∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e → e∈R) ∧
      (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈R) := by
  let H := printedOwnerAndForcedSingletonClosure S P k
  let Z : Set (PrintedRawPairSource (a:=a)) := {d | d∈A ∨ d.rank.1∈printedOldPathFrozenAll K lo}
  have hO (d : PrintedRawPairSource (a:=a)) (hd : d∈Z) (e : PrintedRawPairSource (a:=a))
      (he : H.links d e) : e∈Z := by
    rcases hd with h|h
    · exact Or.inl (he.elim (hOwnA d h e) (hSingA d h e))
    · exact Or.inr (H.sameRank he ▸ h)
  have hZ (d : PrintedRawPairSource (a:=a)) (hd : d∈Z) (p : ParentSpec d.rank)
      (hp : (scheduleNode S d.rank).parent=some p) : ⟨d.side,p.rank.1,p.parent d.index⟩∈Z := by
    rcases hd with h|h
    · exact Or.inl (hA d h p hp)
    · exact Or.inr (printedOldPathFrozenAll_parent_closed K lo d.rank h p hp)
  let Q := (A ∪ printedOldPathSourcePrefixes K lo).toList
  have hQ : ∀ d∈Q,d∈Z := by
    intro d hd
    rcases Finset.mem_union.mp (Finset.mem_toList.mp hd) with h|h
    · exact Or.inl h
    · obtain ⟨m,i,n,hn,rfl⟩ := (printedOldPathSourcePrefixes_mem K lo d).mp h
      exact Or.inr ⟨m,i,n,hn,rfl⟩
  obtain ⟨R,hR,hRanks,hOwn,hP⟩ := H.closeFiniteWithin S Q Z hQ hO hZ
  exact ⟨R,fun d hd=>hR d (Finset.mem_toList.mpr hd),hRanks,
    fun d hd e he=>hOwn d hd e (Or.inl he),fun d hd e he=>hOwn d hd e (Or.inr he),hP⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedCloseOldPathSourcePrefixes


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem TypedPairFinitePackets.recordMotionCell_exact {a : Ordinal.{u}}
    (B M : TypedPairFinitePackets a) (hB : B.BelowMotion M)
    (c : PrintedLocalMatchCell a) (i : ℕ) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧
      C.facts=insert (c,i,(M.cell c).perm i) B.facts := by
  let j := (M.cell c).perm i
  change ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧
    C.facts=insert (c,i,j) B.facts
  by_cases h : (i,j)∈(B.cell c).graph
  · have he : (c,i,j)∈B.facts := h
    exact ⟨B,fun _ => Finset.Subset.refl _,hB,(Set.insert_eq_of_mem he).symm⟩
  have hi : i∉(B.cell c).domain := by
    intro hx
    change i∈(B.cell c).graph.image Prod.fst at hx
    obtain ⟨⟨s,t⟩,hst,he⟩ := Finset.mem_image.mp hx
    change s=i at he
    subst s
    have ht : j=t := hB c i t hst
    exact h (ht.symm ▸ hst)
  have hj : j∉(B.cell c).range := by
    intro hx
    change j∈(B.cell c).graph.image Prod.snd at hx
    obtain ⟨⟨s,t⟩,hst,he⟩ := Finset.mem_image.mp hx
    change t=j at he
    subst t
    have he := (M.cell c).perm.injective (hB c s j hst)
    subst s
    exact h hst
  refine ⟨B.insertFresh c i j hi hj,B.insertFresh_monotone c i j hi hj,?_,
    B.facts_insertFresh c i j hi hj⟩
  intro d s t he
  have e : (d,s,t)∈(B.insertFresh c i j hi hj).facts := he
  rw [B.facts_insertFresh c i j hi hj] at e
  rcases Set.mem_insert_iff.mp e with e|e
  · injection e with h₁ h₂
    rcases Prod.mk.inj h₂ with ⟨h₃,h₄⟩
    subst d; subst s; subst t
    rfl
  · exact hB d s t e

def TypedPairFinitePackets.motionReadFacts {a : Ordinal.{u}} (M : TypedPairFinitePackets a)
    (slots : List (PrintedLocalMatchCell a × ℕ)) : Set (PrintedLocalMatchCell a × ℕ × ℕ) :=
  {q | (q.1,q.2.1)∈slots ∧ q.2.2=(M.cell q.1).perm q.2.1}

theorem TypedPairFinitePackets.motionReadFacts_cons {a : Ordinal.{u}} (M : TypedPairFinitePackets a)
    (c : PrintedLocalMatchCell a) (i : ℕ) (slots : List (PrintedLocalMatchCell a × ℕ)) :
    M.motionReadFacts ((c,i)::slots) =
      insert (c,i,(M.cell c).perm i) (M.motionReadFacts slots) := by
  ext ⟨d,j,m⟩
  simp only [motionReadFacts,Set.mem_ofPred_eq,List.mem_cons,Prod.mk.injEq,Set.mem_insert_iff]
  constructor
  · rintro ⟨h|h,e⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact Or.inl ⟨rfl,rfl,e⟩
    · exact Or.inr ⟨h,e⟩
  · rintro (⟨rfl,rfl,e⟩|⟨h,e⟩)
    · exact ⟨Or.inl ⟨rfl,rfl⟩,e⟩
    · exact ⟨Or.inr h,e⟩

theorem TypedPairFinitePackets.recordMotionReads_exact {a : Ordinal.{u}}
    (B M : TypedPairFinitePackets a) (hB : B.BelowMotion M) (hFin : B.facts.Finite)
    (slots : List (PrintedLocalMatchCell a × ℕ)) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧ C.facts.Finite ∧
      C.facts=B.facts ∪ M.motionReadFacts slots := by
  induction slots generalizing B with
  | nil =>
    refine ⟨B,fun _=>Finset.Subset.refl _,hB,hFin,?_⟩
    simp [motionReadFacts]
  | cons f fs ih =>
    obtain ⟨E,hEB,hEM,hE⟩ := B.recordMotionCell_exact M hB f.1 f.2
    have hEF : E.facts.Finite := by rw [hE]; exact hFin.insert _
    obtain ⟨C,hCE,hCM,hCF,hC⟩ := ih E hEM hEF
    refine ⟨C,includes_trans hEB hCE,hCM,hCF,?_⟩
    rw [hC,hE]
    rcases f with ⟨c,i⟩
    rw [M.motionReadFacts_cons]
    ext q
    simp only [Set.mem_union,Set.mem_insert_iff]
    tauto

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.recordMotionReads_exact


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- The exact one or two local graph reads needed to track one
physical child, separately from its earlier physical parent. -/
def printedLocalChildReads {a : Ordinal.{u}} (P : PairWindowSpec)
    (k r : Rank a) (s : Bool) (p : ℕ) (u : (P.childAt k r s).Digit) :
    List (PrintedLocalMatchCell a × ℕ) :=
  if h₀ : r.1<k.1 then
    let e : (P.childAt k r s).Digit ≃ ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s h₀))
    [(.prefixCell r p,e u)]
  else if h₁ : r=k then
    let g : P.childAt k r s=.split (P.privatePart s) := by
      rw [h₁]
      simp [PairWindowSpec.childAt]
    let e : (P.childAt k r s).Digit ≃ SplitChildDigit (P.privatePart s) :=
      Equiv.cast (congrArg PairChildSpec.Digit g)
    match (e u).1 with
    | .inl j => [(PrintedLocalMatchCell.shared (a:=a) p,j)]
    | .inr j => [(PrintedLocalMatchCell.privateCell (a:=a) s p,j)]
  else if h₂ : r.1=k.1+1 then
    let e : (P.childAt k r s).Digit ≃ FirstSuccessorChildDigit P.occurs (fun b=> !(P.privatePart b)) s :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h₂ s))
    let t := (e u).1
    let i := (e u).2.1
    let sig := fun b=> !(P.privatePart b)
    let g : PrintedLocalMatchCell a×ℕ := (PrintedLocalMatchCell.firstClass (a:=a) p t.1,i)
    if hSide : sig s=true then [g]
    else
      let raw := classMemberRaw t.1 sig s t.2.2 (Bool.eq_false_of_not_eq_true hSide)
      [g,(PrintedLocalMatchCell.firstMember (a:=a) s p t.1 i,raw.symm ((e u).2.2))]
  else if h₃ : r.1=k.1+2 ∧ P.extra s=true then
    let e : (P.childAt k r s).Digit ≃ ℕ×ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h₃.1 s h₃.2))
    let d := e u
    [(.extraClass s p,d.1),(.extraMember s p d.1,d.2)]
  else
    let e : (P.childAt k r s).Digit ≃ ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit
        (show P.childAt k r s=.plain by
          have ne : r.1≠k.1 := fun e=>h₁ (Subtype.ext e)
          simp [PairWindowSpec.childAt,ne,h₂,h₃]))
    [(.ordinary s r p,e u)]

theorem TypedPairFinitePackets.legalLocalGraph_of_recorded_reads {a : Ordinal.{u}}
    (B M : TypedPairFinitePackets a) (P : PairWindowSpec)
    (k r : Rank a) (s : Bool) (p : ℕ) (u : (P.childAt k r s).Digit)
    (hRead : M.motionReadFacts (printedLocalChildReads P k r s p u)⊆B.facts) :
    B.legalLocalGraph P k r s p u (M.childPerm P k r s p u) := by
  have hc (c : PrintedLocalMatchCell a) (i : ℕ) (hi : (c,i)∈printedLocalChildReads P k r s p u) :
      (i,(M.cell c).perm i)∈(B.cell c).graph := by
    have h : (c,i,(M.cell c).perm i)∈B.facts := hRead ⟨hi,rfl⟩
    exact h
  by_cases h₀ : r.1<k.1
  · let e : (P.childAt k r s).Digit ≃ ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s h₀))
    have g := hc (.prefixCell r p) (e u) (by rw [printedLocalChildReads,dite_eq_left h₀]; simp [e])
    unfold legalLocalGraph childPerm
    rw [dite_eq_left h₀,dite_eq_left h₀]
    change (e u,e (e.symm ((M.commonPrefix r p).perm (e u))))∈(B.commonPrefix r p).graph
    rw [Equiv.apply_symm_apply]
    exact g
  · by_cases h₁ : r=k
    · subst r
      let h := show P.childAt k k s=.split (P.privatePart s) by simp [PairWindowSpec.childAt]
      let e : (P.childAt k k s).Digit≃SplitChildDigit (P.privatePart s) :=
        Equiv.cast (congrArg PairChildSpec.Digit h)
      unfold legalLocalGraph childPerm
      rw [dite_eq_right (lt_irrefl _),dite_eq_left rfl,dite_eq_right (lt_irrefl _),dite_eq_left rfl]
      change finiteTypedSplitGraph (B.commonSplit p) (B.privateSplit s p) (e u)
        (e (e.symm (typedSplitChildPermutation (P.privatePart s) (M.commonSplit p) (M.privateSplit s p) (e u))))
      rw [Equiv.apply_symm_apply]
      cases hS : (e u).1 with
      | inl i =>
        have g := hc (PrintedLocalMatchCell.shared (a:=a) p) i (by
          rw [printedLocalChildReads,dite_eq_right (lt_irrefl _),dite_eq_left rfl]
          change (PrintedLocalMatchCell.shared p,i)∈(match (e u).1 with
            | .inl j=>[(PrintedLocalMatchCell.shared (a:=a) p,j)]
            | .inr j=>[(PrintedLocalMatchCell.privateCell (a:=a) s p,j)])
          rw [hS]
          simp)
        change (match (e u).1,Sum.map (M.commonSplit p).perm (M.privateSplit s p).perm (e u).1 with
          | .inl i,.inl j=> (i,j)∈(B.commonSplit p).graph
          | .inr i,.inr j=> (i,j)∈(B.privateSplit s p).graph
          | _,_=>False)
        rw [hS]
        exact g
      | inr i =>
        have g := hc (PrintedLocalMatchCell.privateCell (a:=a) s p) i (by
          rw [printedLocalChildReads,dite_eq_right (lt_irrefl _),dite_eq_left rfl]
          change (PrintedLocalMatchCell.privateCell s p,i)∈(match (e u).1 with
            | .inl j=>[(PrintedLocalMatchCell.shared (a:=a) p,j)]
            | .inr j=>[(PrintedLocalMatchCell.privateCell (a:=a) s p,j)])
          rw [hS]
          simp)
        change (match (e u).1,Sum.map (M.commonSplit p).perm (M.privateSplit s p).perm (e u).1 with
          | .inl i,.inl j=> (i,j)∈(B.commonSplit p).graph
          | .inr i,.inr j=> (i,j)∈(B.privateSplit s p).graph
          | _,_=>False)
        rw [hS]
        exact g
    · by_cases h₂ : r.1=k.1+1
      · let sig := fun b=> !(P.privatePart b)
        let e : (P.childAt k r s).Digit ≃ FirstSuccessorChildDigit P.occurs sig s :=
          Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h₂ s))
        generalize H : e u = d
        obtain ⟨kind,i,m⟩ := d
        have classRead := hc (PrintedLocalMatchCell.firstClass (a:=a) p kind.1) i (by
          rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂]
          change (PrintedLocalMatchCell.firstClass (a:=a) p kind.1,i)∈
            (if h : sig s=true then [(PrintedLocalMatchCell.firstClass (a:=a) p (e u).1.1,(e u).2.1)] else
              [(PrintedLocalMatchCell.firstClass (a:=a) p (e u).1.1,(e u).2.1),(PrintedLocalMatchCell.firstMember (a:=a) s p (e u).1.1 (e u).2.1,
                (classMemberRaw (e u).1.1 sig s (e u).1.2.2 (Bool.eq_false_of_not_eq_true h)).symm (e u).2.2)])
          rw [H]
          split_ifs <;> simp)
        unfold legalLocalGraph childPerm
        rw [dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂,
          dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂]
        let c := typedClassChildPermutation P.occurs sig s (M.firstClasses p) (M.firstMembers s p)
        change ∃ t : ActiveClassKind P.occurs s, ∃ i j : ℕ, (i,j)∈(B.firstClasses p t.1).graph ∧
          ((∃ h : sig s=true, ∃ m : printedMemberOnSide t.1 sig s,
            e u=⟨t,i,m⟩ ∧ e (e.symm (c (e u)))=⟨t,j,m⟩) ∨
          ∃ h : sig s=false, ∃ l m : ℕ, (l,m)∈(B.firstMembers s p t.1 i).graph ∧
            e u=⟨t,i,classMemberRaw t.1 sig s t.2.2 h l⟩ ∧
            e (e.symm (c (e u)))=⟨t,j,classMemberRaw t.1 sig s t.2.2 h m⟩)
        rw [Equiv.apply_symm_apply,H]
        let j := (M.firstClasses p kind.1).perm i
        refine ⟨kind,i,j,classRead,?_⟩
        by_cases hS : sig s=true
        · refine Or.inl ⟨hS,m,rfl,?_⟩
          change (⟨kind,j,typedClassMemberPermutation kind.1 sig s kind.2.2
            (M.firstMembers s p kind.1 i) m⟩ : FirstSuccessorChildDigit P.occurs sig s)=⟨kind,j,m⟩
          rw [typedClassMemberPermutation,dite_eq_left hS]
          rfl
        · let hF := Bool.eq_false_of_not_eq_true hS
          let raw := classMemberRaw kind.1 sig s kind.2.2 hF
          let l := raw.symm m
          let n := (M.firstMembers s p kind.1 i).perm l
          have memberRead := hc (PrintedLocalMatchCell.firstMember (a:=a) s p kind.1 i) l (by
            rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂]
            change (PrintedLocalMatchCell.firstMember (a:=a) s p kind.1 i,l)∈
              (if h : sig s=true then [(PrintedLocalMatchCell.firstClass (a:=a) p (e u).1.1,(e u).2.1)] else
                [(PrintedLocalMatchCell.firstClass (a:=a) p (e u).1.1,(e u).2.1),(PrintedLocalMatchCell.firstMember (a:=a) s p (e u).1.1 (e u).2.1,
                  (classMemberRaw (e u).1.1 sig s (e u).1.2.2 (Bool.eq_false_of_not_eq_true h)).symm (e u).2.2)])
            rw [dite_eq_right hS,H]
            simp [l,raw])
          refine Or.inr ⟨hF,l,n,memberRead,?_,?_⟩
          · rw [show raw l=m from raw.apply_symm_apply _]
          · change (⟨kind,j,typedClassMemberPermutation kind.1 sig s kind.2.2
              (M.firstMembers s p kind.1 i) m⟩ : FirstSuccessorChildDigit P.occurs sig s)=⟨kind,j,raw n⟩
            rw [typedClassMemberPermutation,dite_eq_right hS]
            rfl
      · by_cases h₃ : r.1=k.1+2 ∧ P.extra s=true
        · let e : (P.childAt k r s).Digit ≃ (ℕ×ℕ) :=
          Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h₃.1 s h₃.2))
          have g₀ := hc (.extraClass s p) (e u).1 (by
            rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃]
            change _ ∈ [(PrintedLocalMatchCell.extraClass s p,(e u).1),
                (PrintedLocalMatchCell.extraMember s p (e u).1,(e u).2)]
            simp)
          have g₁ := hc (.extraMember s p (e u).1) (e u).2 (by
            rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃]
            change _ ∈ [(PrintedLocalMatchCell.extraClass s p,(e u).1),
                (PrintedLocalMatchCell.extraMember s p (e u).1,(e u).2)]
            simp)
          unfold legalLocalGraph childPerm
          rw [dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃,
            dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃]
          let c := typedExtraChildPermutation (M.extraClasses s p) (M.extraMembers s p)
          change ((e u).1,(e (e.symm (c (e u)))).1)∈(B.extraClasses s p).graph ∧
            ((e u).2,(e (e.symm (c (e u)))).2)∈(B.extraMembers s p (e u).1).graph
          rw [Equiv.apply_symm_apply]
          exact ⟨g₀,g₁⟩
        · let e : (P.childAt k r s).Digit ≃ ℕ :=
            Equiv.cast (congrArg PairChildSpec.Digit
              (show P.childAt k r s=.plain by
                have ne : r.1≠k.1 := fun E=>h₁ (Subtype.ext E)
                simp [PairWindowSpec.childAt,ne,h₂,h₃]))
          have g := hc (.ordinary s r p) (e u) (by
            rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃]
            simp [e])
          unfold legalLocalGraph childPerm
          rw [dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃,
            dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃]
          change (e u,e (e.symm ((M.ordinary s r p).perm (e u))))∈(B.ordinary s r p).graph
          rw [Equiv.apply_symm_apply]
          exact g

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.legalLocalGraph_of_recorded_reads


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedRawRosterReads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (Q : List (PrintedRawPairSource (a:=a))) : List (PrintedLocalMatchCell a × ℕ) :=
  Q.flatMap fun d => printedLocalChildReads P k d.rank d.side
    (pairRawParentKey P S k d.rank d.side d.index)
    (actualPairRankPosition S P k d.rank d.side d.index).2

/-- Restrict one completed motion to the stated ancestor-closed
roster. The resulting packet adds exactly the local support reads;
a virtual class does not invisibly install a spare raw member.
The exact fact identity is usable in occupancy inversions, unlike
ordinary monotonic finite closure. -/
theorem TypedPairFinitePackets.freezeRawRoster_exact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B M : TypedPairFinitePackets a) (hB : B.BelowMotion M) (hf : B.facts.Finite)
    (Q : List (PrintedRawPairSource (a:=a)))
    (hAnc : ∀ d∈Q, ∀ p : ParentSpec d.rank, (scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈Q) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧ C.facts.Finite ∧
      C.facts=B.facts ∪ M.motionReadFacts (printedRawRosterReads S P k Q) ∧
      ∀ d∈Q, C.stableVertex P S k d.rank d.side d.index
        ((M.installedReindex P S k d.side).perm d.rank d.index) := by
  obtain ⟨C,hI,hM,hFin,hFacts⟩ := B.recordMotionReads_exact M hB hf (printedRawRosterReads S P k Q)
  refine ⟨C,hI,hM,hFin,hFacts,?_⟩
  have hC (d : PrintedRawPairSource (a:=a)) (hd : d∈Q) :
      C.legalLocalGraph P k d.rank d.side (pairRawParentKey P S k d.rank d.side d.index)
        (actualPairRankPosition S P k d.rank d.side d.index).2
        (actualPairRankPosition S P k d.rank d.side ((M.installedReindex P S k d.side).perm d.rank d.index)).2 := by
    rw [M.installedReindex_child]
    apply C.legalLocalGraph_of_recorded_reads M
    intro x hx
    rw [hFacts]
    exact Or.inr (by
      obtain ⟨hy,e⟩ := hx
      exact ⟨List.mem_flatMap.mpr ⟨d,hd,hy⟩,e⟩)
  intro d hd
  let A := fun s r i j => ((⟨s,r,i⟩ : PrintedRawPairSource (a:=a))∈Q) ∧
    j=(M.installedReindex P S k s).perm r i
  have ha : ∀ s r i j, A s r i j →
      ∀ p : ParentSpec r, (scheduleNode S r).parent=some p → A s p.rank.1 (p.parent i) (p.parent j) := by
    rintro s r i j ⟨hq,rfl⟩ p hp
    exact ⟨hAnc _ hq p hp,(M.installedReindex P S k s).parent r p
      (((printedDiagramAddressData S).nodeParent r).trans hp) i⟩
  intro D hD
  have hChild : ∀ s r i j, A s r i j →
      D.childPerm P k r s (pairRawParentKey P S k r s i) (actualPairRankPosition S P k r s i).2 =
        (actualPairRankPosition S P k r s j).2 := by
    rintro s r i j ⟨hMem,rfl⟩
    exact D.legalLocalGraph_matches _ _ _ _ _ _ _
      (legalLocalGraph_mono hD _ _ _ _ _ _ _ (hC ⟨s,r,i⟩ hMem))
  exact D.installedReindex_matches_rosters P S k A ha hChild d.side d.rank d.index _
    ⟨hd,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.freezeRawRoster_exact


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem PrintedLocalMatchCell.explicitRank_of_childRead {a : Ordinal.{u}}
    (P : PairWindowSpec) (k r s p) (u : (P.childAt k r s).Digit)
    (c : PrintedLocalMatchCell a) (j : ℕ) (q : Rank a)
    (hc : (c,j)∈printedLocalChildReads P k r s p u) (hq : c.explicitRank=some q) :
    q=r := by
  unfold printedLocalChildReads at hc
  split at hc
  · simp only [List.mem_singleton] at hc
    obtain rfl := congrArg Prod.fst hc
    exact (Option.some.inj hq).symm
  · split at hc
    · dsimp only at hc
      split at hc <;> simp only [List.mem_singleton] at hc <;>
        obtain rfl := congrArg Prod.fst hc <;> cases hq
    · split at hc
      · dsimp only at hc
        split at hc
        · simp only [List.mem_singleton] at hc
          obtain rfl := congrArg Prod.fst hc
          cases hq
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with H|H <;> obtain rfl := congrArg Prod.fst H <;> cases hq
      · split at hc
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with H|H <;> obtain rfl := congrArg Prod.fst H <;> cases hq
        · simp only [List.mem_singleton] at hc
          obtain rfl := congrArg Prod.fst hc
          exact (Option.some.inj hq).symm

theorem TypedPairFinitePackets.occupiedOrdinals_of_frozen_roster {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B M C : TypedPairFinitePackets a) (Q : List (PrintedRawPairSource (a:=a)))
    (hC : C.facts=B.facts ∪ M.motionReadFacts (printedRawRosterReads S P k Q)) :
    C.occupiedOrdinals ⊆ B.occupiedOrdinals ∪ {q | ∃ d∈Q,d.rank.1=q} := by
  rintro q ⟨d,hd,r,hr,rfl⟩
  rw [hC] at hd
  rcases hd with hb|⟨hm,_⟩
  · exact Or.inl ⟨d,hb,r,hr,rfl⟩
  · obtain ⟨e,he,hRead⟩ := List.mem_flatMap.mp hm
    have hRank := d.1.explicitRank_of_childRead P k e.rank e.side _ _ d.2.1 r hRead hr
    exact Or.inr ⟨e,he,(congrArg Subtype.val hRank).symm⟩

theorem printedFreezeActualOldPathPrefixes {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (B : TypedPairFinitePackets a)
    (hB : B.facts.Finite)
    (K : Option Bool→PrintedOldPathBank.{u,v} S) (lo : ℕ)
    (A : Finset (PrintedRawPairSource (a:=a)))
    (hOwnA : ∀ d∈A,∀ e,d.SameOwner S P k e → e∈A)
    (hSingA : ∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e → e∈A)
    (hA : ∀ d∈A,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      ⟨d.side,p.rank.1,p.parent d.index⟩∈A)
    (hWarp : ∀ m i n,n<lo →
      (B.installedReindex P S k (printedOldPathModeSide m)).perm ((K m).rung i n) ((K m).src i n)=
        (K m).tgt i n) :
    ∃ C : TypedPairFinitePackets a, ∃ R : Finset (PrintedRawPairSource (a:=a)),
      C.Includes B ∧ C.facts.Finite ∧ A ∪ printedOldPathSourcePrefixes K lo ⊆ R ∧
      C.occupiedOrdinals ⊆ (B.occupiedOrdinals ∪ ↑(A.image (fun d=>d.rank.1))) ∪
        printedOldPathFrozenAll K lo ∧
      (∀ d∈R,d∈A ∨ d.rank.1∈printedOldPathFrozenAll K lo) ∧
      (∀ d∈R,∀ e,d.SameOwner S P k e → e∈R) ∧
      (∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e → e∈R) ∧
      (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈R) ∧
      (∀ d∈R,C.stableVertex P S k d.rank d.side d.index
         ((B.installedReindex P S k d.side).perm d.rank d.index)) ∧
      (∀ m i n,n<lo → C.stableVertex P S k ((K m).rung i n) (printedOldPathModeSide m)
        ((K m).src i n) ((K m).tgt i n)) := by
  obtain ⟨R,hAR,hRank,hO,hS,hP⟩ := printedCloseOldPathSourcePrefixes S P k K lo A hOwnA hSingA hA
  obtain ⟨C,hBC,_,hC,hFact,hInstalled⟩ := B.freezeRawRoster_exact S P k B B.belowOwnMotion hB R.toList
    (fun d hd p hp=>Finset.mem_toList.mpr (hP d (Finset.mem_toList.mp hd) p hp))
  refine ⟨C,R,hBC,hC,hAR,?_,hRank,hO,hS,hP,
    fun d hd=>hInstalled d (Finset.mem_toList.mpr hd),?_⟩
  · intro r hr
    rcases TypedPairFinitePackets.occupiedOrdinals_of_frozen_roster S P k B B C R.toList hFact hr with hb|⟨d,hd,rfl⟩
    · exact Or.inl (Or.inl hb)
    · rcases hRank d (Finset.mem_toList.mp hd) with hR|hR
      · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨d,hR,rfl⟩))
      · exact Or.inr hR
  · intro m i n hn
    let d : PrintedRawPairSource (a:=a) := ⟨printedOldPathModeSide m,(K m).rung i n,(K m).src i n⟩
    have hd := (printedOldPathSourcePrefixes_mem K lo d).mpr ⟨m,i,n,hn,rfl⟩
    have H := hInstalled d (Finset.mem_toList.mpr (hAR (Finset.mem_union_right _ hd)))
    change C.stableVertex P S k ((K m).rung i n) (printedOldPathModeSide m) ((K m).src i n)
      ((B.installedReindex P S k (printedOldPathModeSide m)).perm ((K m).rung i n) ((K m).src i n)) at H
    rw [hWarp m i n hn] at H
    exact H

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedFreezeActualOldPathPrefixes


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Two physical payload/path slots in the same tree cannot have equal raw values
unless they are the same owner. Beyond the split the two entire trees can
differ: cross-side equality of their sequence codes then is not a constraint. -/
def PairWindowSpec.PointOwnersDistinct {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S)) : Prop :=
  ∀ r : Rank a, (r.1=0 ∨ IsSuccLimit r.1) → ∀ b c,
    (b=c ∨ r.1≤k.1) → ∀ i j, z b r i=z c r j →
      P.vertexOwner S k r b i=P.vertexOwner S k r c j

/-- A limit roster has only common-prefix rungs precisely at/below the split. -/
theorem printedWholeTreeBelow_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Rank a)) (k r : Rank a) (hr : IsSuccLimit r.1) :
    (∀ n, (scheduleLadder L r hr n).1.1 < k.1) ↔ r.1≤k.1 := by
  constructor
  · intro h
    by_contra hn
    have ht : k.1<r.1 := lt_of_not_ge hn
    let f : Iio r.1 → Rank a := fun t => ⟨t.1,show t.1<a from (show t.1<r.1 from t.2).trans (show r.1<a from r.2)⟩
    let : Countable (Rank a) := hc
    have hC : Countable (Iio r.1) := (show Injective f from fun _ _ e => Subtype.ext (congrArg (fun t : Rank a => t.val) e)).countable
    obtain ⟨n,hn'⟩ := L.cofinal r.1 hr hC k.1 ht
    exact (not_lt_of_ge hn') (h n)
  · intro h n
    exact (scheduleLadder L r hr n).2.trans_le h

theorem printedWholeTree_has_sideRung_of_split_below {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Rank a)) (k r : Rank a) (hr : IsSuccLimit r.1) (hk : k.1<r.1) :
    ∃ n, k.1<(scheduleLadder L r hr n).1.1 := by
  let f : Iio r.1 → Rank a := fun t => ⟨t.1,show t.1<a from (show t.1<r.1 from t.2).trans (show r.1<a from r.2)⟩
  let : Countable (Rank a) := hc
  have hC : Countable (Iio r.1) := (show Injective f from fun _ _ e => Subtype.ext (congrArg (fun t : Rank a => t.val) e)).countable
  have h' : Order.succ k.1<r.1 :=
    lt_of_le_of_ne (Order.succ_le_of_lt hk) (hr.succ_ne _)
  obtain ⟨n,hn⟩ := L.cofinal r.1 hr hC (Order.succ k.1) h'
  exact ⟨n,(Order.lt_succ _).trans_le hn⟩

theorem vertexEq_of_raw_same_point {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (r : Rank a)
    (hr : ¬ ∃ p, p+1=r.1)
    (x y : Diagram (printedDiagramSpec S))
    (hBefore : ∀ q : Rank a, q.1<r.1 → x q=y q)
    (i j : ℕ) (hEq : x r i=y r j) :
    vertexEq (printedDiagramSpec S) x y r i j := by
  let D := printedDiagramSpec S
  cases e : D.shape r with
  | base h =>
    exact (vertexEq_shapeCast D x y r _ e i j).mpr
      (congrArg (Eq.mp (congrArg Shape.Entry e)) hEq)
  | successor s h p =>
    exact (hr ⟨s.1.1,h⟩).elim
  | limit h l code =>
    apply (vertexEq_shapeCast D x y r _ e i j).mpr
    let p := Eq.mp (congrArg Shape.Entry e) (x r i)
    let q := Eq.mp (congrArg Shape.Entry e) (y r j)
    have he : p=q := congrArg (Eq.mp (congrArg Shape.Entry e)) hEq
    intro n
    change vertexEq D x y (l n).1 (prefixRead n (code n) p) (prefixRead n (code n) q)
    rw [← he]
    exact (vertexEq_dependsOnPrefix D x y x x (l n).1 (fun _ _=>rfl)
      (fun t ht => (hBefore t (ht.trans_lt (l n).2)).symm) _ _).mpr
        ((readsFullVertex L hc D (l n).1).equivalence.refl (x,prefixRead n (code n) p))

set_option maxHeartbeats 1400000 in
theorem printedPhysicalSplitSort_point_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (k : Rank a) (x y : Diagram (printedDiagramSpec S))
    (N : RawReindexing (printedDiagramSpec S))
    (hDiff : printedPhysicalSplitPrivate (printedDiagramSpec S) x y k false=true ∨
      printedPhysicalSplitPrivate (printedDiagramSpec S) x y k true=true)
    (occurs : SplitClassKind→Prop) (hTwo : occurs .twoSided)
    (Local : ∀ par, PrintedPhysicalSplitLocal S hc tag E Q T k x y N par) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
    let hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
    ∀ R : ∀ b, PrintedChartLocalEnumeration S P k b,
      (∀ b p₀, R b k p₀ =
        (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b)) →
      let F := printedCorpusSortPair S P k N R
      let z := fun b=>(F b).map (if b then C y else C x)
      (∀ r : Rank a, r.1<k.1 → z false r=z true r) →
      (¬ ∃ p, p+1=k.1) →
      ∀ i j, z false k i=z true k j →
        P.vertexOwner S k k false i=P.vertexOwner S k k true j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
  let hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  dsimp only
  intro R hRLocal
  let B (b : Bool) := printedSortFromLocalEnumeration S P k b (R b)
  let F := printedCorpusSortPair S P k N R
  let z := fun b=>(F b).map (if b then C y else C x)
  intro hBefore hUnaddr i j hRaw
  obtain ⟨u,rfl⟩ := ((F false).perm k).surjective i
  obtain ⟨v,rfl⟩ := ((F true).perm k).surjective j
  have hV := vertexEq_of_raw_same_point S hc k hUnaddr (z false) (z true) hBefore _ _ hRaw
  have eV := (readsFullVertex L hc D k).equivalence
  have ex : VertexComparison D id k (C x,u) (z false,(F false).perm k u) :=
    (F false).matchVertex (C x) k u
  have ey : VertexComparison D id k (C y,v) (z true,(F true).perm k v) :=
    (F true).matchVertex (C y) k v
  have em : VertexComparison D id k (z false,(F false).perm k u) (z true,(F true).perm k v) := hV
  have hs : vertexEq D (C x) (C y) k u v := eV.trans ex (eV.trans em (eV.symm ey))
  have hUnit : Subsingleton (scheduleNode S k).physicalParent := by
    rw [scheduleNode_notSuccessor S k hUnaddr]
    exact inferInstanceAs (Subsingleton Unit)
  let w := N.perm k v
  let par := (scheduleNode S k).parentSlot u
  have hPar : (scheduleNode S k).parentSlot w=par := hUnit.elim _ _
  let d := (Local par).slots false |>.symm ⟨u,rfl⟩
  let e := (Local par).slots true |>.symm ⟨w,hPar⟩
  have oldDigit (b : Bool) (i : ℕ) (pa : (scheduleNode S k).physicalParent)
      (ha : (scheduleNode S k).parentSlot i=pa) :
      P.splitDigitRaw S k b ((B b).perm k i)=((Local pa).slots b).symm ⟨i,ha⟩ := by
    subst pa
    unfold PairWindowSpec.splitDigitRaw B
    rw [printedSortFromLocalEnumeration_reads S P k b _ k i,hRLocal b]
    let cast : (P.childAt k k b).Digit ≃
        SplitChildDigit (printedPhysicalSplitPrivate D x y k b) :=
      Equiv.cast (congrArg PairChildSpec.Digit (hChild b))
    let crt := (Local ((scheduleNode S k).parentSlot i)).slots b
    change cast ((cast.trans crt).symm ⟨i,rfl⟩)=crt.symm ⟨i,rfl⟩
    exact cast.apply_symm_apply _
  have hl : P.splitDigitRaw S k false ((F false).perm k u)=d := oldDigit false u par rfl
  have hr : P.splitDigitRaw S k true ((F true).perm k v)=e := oldDigit true w par hPar
  apply (P.vertexOwner_atSplit_cross S k _ _).mpr
  refine ⟨hUnit.elim _ _,?_⟩
  rw [hl,hr]
  apply ((Local par).key_iff d e).mp
  simpa [d,e,w] using hs

theorem PairWindowSpec.pointOwnersDistinct_of_aligned_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool → Diagram (printedDiagramSpec S))
    (hGeneric : ∀ b, z b ∈ printedGenericDiagrams (printedDiagramSpec S))
    (hRow : ∀ r : Rank a, r.1<k.1 → z false r=z true r)
    (hSplit : (¬ ∃ p,p+1=k.1) → ∀ i j, z false k i=z true k j →
        P.vertexOwner S k k false i=P.vertexOwner S k k true j) :
    P.PointOwnersDistinct S k z := by
  have cross (r : Rank a) (hNS : ¬∃ p,p+1=r.1) (hr : r.1≤k.1) (i j : ℕ)
      (he : z false r i=z true r j) :
      P.vertexOwner S k r false i=P.vertexOwner S k r true j := by
    rcases lt_or_eq_of_le hr with hearly | heq
    · have ei : i=j := hGeneric true r ((congrFun (hRow r hearly) i).symm.trans he)
      simp [PairWindowSpec.vertexOwner,hearly,ei]
    · obtain rfl : r=k := Subtype.ext heq
      exact hSplit hNS i j he
  intro r hPoint b c hb i j e
  obtain rfl | hc := hb
  · have hi : i=j := hGeneric b r e
    rw [hi]
  have hNS : ¬∃ p,p+1=r.1 := by
    rintro ⟨p,hp⟩
    rcases hPoint with h0 | hl
    · have ht : p<p+1 := by simpa only [Order.succ_eq_add_one] using Order.lt_succ p
      exact (not_lt_zero (ht.trans_eq (hp.trans h0))).elim
    · exact hl.succ_ne p (by simpa only [Order.succ_eq_add_one] using hp)
  cases b <;> cases c
  · have hi : i=j := hGeneric false r e
    rw [hi]
  · exact cross r hNS hc i j e
  · exact (cross r hNS hc j i e.symm).symm
  · have hi : i=j := hGeneric true r e
    rw [hi]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.vertexEq_of_raw_same_point
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitSort_point_owner
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.pointOwnersDistinct_of_aligned_split


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Legal full physical reindexing transports the distinct-point predicate;
cross-side comparison uses the same whole-tree automorphism exactly when
all the addressed rungs are in the shared prefix. -/
theorem PairWindowSpec.PhysicalPairMotion.keeps_pointOwnersDistinct
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec}
    {S : PrintedSchedule L a} {k : Rank a}
    (F : P.PhysicalPairMotion S k) (z : Bool → Diagram (printedDiagramSpec S))
    (h : P.PointOwnersDistinct S k z) :
    P.PointOwnersDistinct S k (fun b => (F.side b).map (z b)) := by
  let D := printedDiagramSpec S
  intro r hPoint b c hTree i j he
  obtain ⟨u,rfl⟩ := ((F.side b).perm r).surjective i
  obtain ⟨v,rfl⟩ := ((F.side c).perm r).surjective j
  apply (F.vertex r b c u v).mpr
  apply h r hPoint b c hTree u v
  have eqRead (s : Shape r) (e : D.shape r=s) :
      (F.side b).entry r s e (Eq.mp (congrArg Shape.Entry e) (z b r u)) =
        (F.side c).entry r s e (Eq.mp (congrArg Shape.Entry e) (z c r v)) := by
    rw [← (F.side b).cast_map_entry r s e,← (F.side c).cast_map_entry r s e]
    exact congrArg (Eq.mp (congrArg Shape.Entry e)) he
  rcases hPoint with hBase | hLim
  · have e := shape_at_base (D.shape r) hBase
    exact (Equiv.cast (congrArg Shape.Entry e)).injective (eqRead _ e)
  · let e := scheduleShape_limit S r hLim
    let A := (F.side b).paths r hLim (scheduleLadder L r hLim) (S.words r) e
    let B := (F.side c).paths r hLim (scheduleLadder L r hLim) (S.words r) e
    have hAB : A=B := by
      rcases hTree with hs | hr
      · cases hs
        rfl
      · apply Homeomorph.ext
        intro w
        change (F.side b).paths r hLim _ _ e w = (F.side c).paths r hLim _ _ e w
        rw [(F.side b).path_eq_rankPermutationPath,(F.side c).path_eq_rankPermutationPath]
        funext n
        have hp := F.sharedPrefix (scheduleLadder L r hLim n).1
          ((scheduleLadder L r hLim n).2.trans_le hr)
        cases b <;> cases c <;> simp_all [rankPermutationPath]
    have hE := eqRead _ e
    change A (Eq.mp (congrArg Shape.Entry e) (z b r u)) =
      B (Eq.mp (congrArg Shape.Entry e) (z c r v)) at hE
    rw [←hAB] at hE
    exact (Equiv.cast (congrArg Shape.Entry e)).injective (A.injective hE)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.keeps_pointOwnersDistinct


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- Whole-tree mode. A private occurrence at the split rank still uses the
common tree of its proper rungs. -/
def printedOldPathMode {a : Ordinal.{u}} (k : Rank a) (d : PrintedRawPairSource (a:=a)) :
    Option Bool :=
  if d.rank.1≤k.1 then none else some d.side

def printedOldPathData {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S))
    (d : PrintedRawPairSource (a:=a)) (hd : IsSuccLimit d.rank.1) : ℕ→ℕ :=
  occurrenceReadRaw P S k z (.path d.side d.rank hd d.index)

theorem printedOldPathData_eq_of_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (d e : PrintedRawPairSource (a:=a)) (hd : IsSuccLimit d.rank.1) (he : IsSuccLimit e.rank.1)
    (h : d.SameOwner S P k e) :
    printedOldPathData P S k z d hd=printedOldPathData P S k z e he := by
  cases d with
  | mk b r i =>
    cases e with
    | mk c q j =>
      obtain ⟨hr,ho⟩ := h
      change r=q at hr
      subst q
      let x : PrintedPairOccurrence a := .path b r hd i
      let y : PrintedPairOccurrence a := .path c r hd j
      have H : P.occurrenceOwner S k x=P.occurrenceOwner S k y :=
        congrArg (PrintedPairOwner.path r) ho
      have D := hz x y H
      exact D

theorem printedOldPathData_prefix_map {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (z : Bool→Diagram (printedDiagramSpec S)) (d : PrintedRawPairSource (a:=a))
    (hd : IsSuccLimit d.rank.1) (n : ℕ) :
    prefixRead n (S.words d.rank n)
      (printedOldPathData P S k (fun s=>(F s).map (z s)) (d.motionImage F) hd)=
    (F d.side).perm (scheduleLadder L d.rank hd n).1
      (prefixRead n (S.words d.rank n) (printedOldPathData P S k z d hd)) := by
  let r := d.rank
  let R := F d.side
  let c := scheduleShape_limit S r hd
  change prefixRead n (S.words r n)
    (occurrenceReadRaw P S k (fun s=>(F s).map (z s)) (.path d.side r hd (R.perm r d.index)))=_
  rw [occurrenceReadRaw_path P S k _ d.side r hd _ _ _ c,
    R.cast_map_entry r _ c]
  exact R.path r hd (scheduleLadder L r hd) (S.words r) c
    (printedOldPathData P S k z d hd) n

def PrintedRawPairSource.oldPathKey {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) : Rank a × PrintedVertexOwner :=
  ⟨d.rank,P.vertexOwner S k d.rank d.side d.index⟩

/-- Select one representative per physical old path, not per side or raw row. -/
theorem printedOldPathOwners_representatives {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (A : Finset (PrintedRawPairSource (a:=a))) (m : Option Bool) :
    ∃ I : Type (u+1), ∃ _ : Finite I, ∃ pick : I→PrintedRawPairSource (a:=a),
      (∀ i,pick i∈A ∧ IsSuccLimit (pick i).rank.1 ∧ printedOldPathMode k (pick i)=m) ∧
      Injective (fun i=>(pick i).oldPathKey S P k) ∧
      ∀ d∈A, IsSuccLimit d.rank.1 → printedOldPathMode k d=m →
        ∃ i,(pick i).SameOwner S P k d := by
  let D := {d : ↥A // IsSuccLimit d.val.rank.1 ∧ printedOldPathMode k d.val=m}
  let key : D→Rank a × PrintedVertexOwner := fun d=>d.val.val.oldPathKey S P k
  let I := range key
  have hI : Finite I := Set.finite_range key
  let pre (i : I) : D := i.2.choose
  have h (i : I) : key (pre i)=i.1 := i.2.choose_spec
  refine ⟨I,hI,fun i=>(pre i).val.val,fun i=>⟨(pre i).val.2,(pre i).2⟩,?_,?_⟩
  · intro i j H
    exact Subtype.ext ((h i).symm.trans (H.trans (h j)))
  · intro d hA hL hM
    let d' : D := ⟨⟨d,hA⟩,hL,hM⟩
    let j : I := ⟨key d',⟨d',rfl⟩⟩
    exact ⟨j,congrArg Prod.fst (h j),congrArg Prod.snd (h j)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOldPathData_prefix_map
#print axioms InvariantsUniversality.Chapter4.Interval.printedOldPathOwners_representatives


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedOldPath_equal_mode_same_tree {a : Ordinal.{u}} (k : Rank a)
    (d e : PrintedRawPairSource (a:=a)) (hr : d.rank=e.rank)
    (h : printedOldPathMode k d=printedOldPathMode k e) :
    d.side=e.side ∨ d.rank.1≤k.1 := by
  by_cases er : d.rank.1≤k.1
  · exact Or.inr er
  · left
    have ee : ¬e.rank.1≤k.1 := hr ▸ er
    simpa only [printedOldPathMode,ite_eq_right er,ite_eq_right ee,Option.some.injEq] using h

theorem printedOldPathData_owner_of_equal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PointOwnersDistinct S k z)
    (d e : PrintedRawPairSource (a:=a)) (hd : IsSuccLimit d.rank.1) (he : IsSuccLimit e.rank.1)
    (hr : d.rank=e.rank) (hm : printedOldPathMode k d=printedOldPathMode k e)
    (H : printedOldPathData P S k z d hd=printedOldPathData P S k z e he) :
    d.oldPathKey S P k=e.oldPathKey S P k := by
  have hs := printedOldPath_equal_mode_same_tree k d e hr hm
  cases d with
  | mk b r i =>
    cases e with
    | mk c q j =>
      change r=q at hr
      subst q
      have H' : z b r i=z c r j := by
        change Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hd)) (z b r i)=
          Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hd)) (z c r j) at H
        exact (Equiv.cast (congrArg Shape.Entry (scheduleShape_limit S r hd))).injective H
      exact Prod.ext rfl (hz r (Or.inr hd) b c hs i j H')

/-- The physical old bank under one legal provisional movement. In the common
mode the moving rung is shared even at a private crossing's limit slot. -/
theorem printedActualOldPathBank {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PointOwnersDistinct S k z)
    (F : P.PhysicalPairMotion S k) (A : Finset (PrintedRawPairSource (a:=a))) (m : Option Bool) :
    ∃ Q : PrintedOldPathBank.{u,u+1} S, ∃ pick : Q.index→PrintedRawPairSource (a:=a),
      (∀ i,pick i∈A ∧ printedOldPathMode k (pick i)=m) ∧
      (∀ i,Q.rank i=(pick i).rank) ∧
      (∀ i,∀ hi : IsSuccLimit (pick i).rank.1,
        Q.source i=printedOldPathData P S k z (pick i) hi ∧
        Q.target i=printedOldPathData P S k (fun b=>(F.side b).map (z b))
          ((pick i).motionImage F.side) hi) ∧
      (∀ d∈A, IsSuccLimit d.rank.1 → printedOldPathMode k d=m →
         ∃ i,(pick i).SameOwner S P k d) := by
  obtain ⟨I,hI,p,hp,hInj,hAll⟩ := printedOldPathOwners_representatives S P k A m
  let _ : Finite I := hI
  let r (i : I) := (p i).rank
  let Lm (i : I) := (hp i).2.1
  let src (i : I) := printedOldPathData P S k z (p i) (Lm i)
  let w := fun b=>(F.side b).map (z b)
  let tgt (i : I) := printedOldPathData P S k w ((p i).motionImage F.side) (Lm i)
  have distinct (i j : I) (D : i≠j) (hr : r i=r j) : src i≠src j := by
    intro h
    exact D (hInj (printedOldPathData_owner_of_equal P S k z hz (p i) (p j)
      (Lm i) (Lm j) hr ((hp i).2.2.trans (hp j).2.2.symm) h))
  have wg := F.keeps_pointOwnersDistinct z hz
  have distinctTarget (i j : I) (D : i≠j) (hr : r i=r j) : tgt i≠tgt j := by
    intro h
    let d := p i
    let e := p j
    have hm := (hp i).2.2.trans (hp j).2.2.symm
    have H := printedOldPathData_owner_of_equal P S k w wg (d.motionImage F.side)
      (e.motionImage F.side) (Lm i) (Lm j) hr hm h
    have Hv := congrArg Prod.snd H
    change P.vertexOwner S k d.rank d.side ((F.side d.side).perm d.rank d.index)=
      P.vertexOwner S k e.rank e.side ((F.side e.side).perm e.rank e.index) at Hv
    have hr' : d.rank=e.rank := hr
    rw [←hr'] at Hv
    have hv := (F.vertex d.rank d.side e.side d.index e.index).1 Hv
    apply D
    apply hInj
    apply Prod.ext hr'
    change P.vertexOwner S k d.rank d.side d.index=P.vertexOwner S k e.rank e.side e.index
    rw [←hr']
    exact hv
  obtain ⟨Q,E,hR,hS,hT⟩ := PrintedOldPathBank.ofDistinct S r Lm src tgt distinct distinctTarget
  refine ⟨Q,fun i=>p (E.symm i),fun i=>⟨(hp (E.symm i)).1,(hp (E.symm i)).2.2⟩,?_,?_,?_⟩
  · intro i
    simpa only [Equiv.apply_symm_apply] using hR (E.symm i)
  · intro i hi
    have hs := hS (E.symm i)
    have ht := hT (E.symm i)
    rw [E.apply_symm_apply] at hs ht
    exact ⟨hs,ht⟩
  · intro d hd hlim hm
    obtain ⟨i,hi⟩ := hAll d hd hlim hm
    exact ⟨E i,by simpa only [Equiv.symm_apply_apply] using hi⟩

theorem printedOldPathData_canonical_rung_map {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (F : P.PhysicalPairMotion S k)
    (z : Bool→Diagram (printedDiagramSpec S)) (d : PrintedRawPairSource (a:=a))
    (hd : IsSuccLimit d.rank.1) (n : ℕ) :
    prefixRead n (S.words d.rank n)
      (printedOldPathData P S k (fun s=>(F.side s).map (z s)) (d.motionImage F.side) hd)=
    (F.side ((printedOldPathMode k d).getD false)).perm (scheduleLadder L d.rank hd n).1
      (prefixRead n (S.words d.rank n) (printedOldPathData P S k z d hd)) := by
  rw [printedOldPathData_prefix_map]
  by_cases h : d.rank.1≤k.1
  · simp only [printedOldPathMode,ite_eq_left h,Option.getD_none]
    have hh := (scheduleLadder L d.rank hd n).2.trans_le h
    cases eq : d.side
    · rfl
    · rw [←F.sharedPrefix _ hh]
  · simp only [printedOldPathMode,ite_eq_right h,Option.getD_some]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualOldPathBank



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

structure PrintedActualBranchBank {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (F : P.PhysicalPairMotion S k)
    (A : Finset (PrintedRawPairSource (a:=a))) where
  bank : Option Bool→PrintedOldPathBank.{u,u+1} S
  pick : ∀ m,(bank m).index→PrintedRawPairSource (a:=a)
  old : ∀ m i,pick m i∈A
  mode : ∀ m i,printedOldPathMode k (pick m i)=m
  rank_eq : ∀ m i,(bank m).rank i=(pick m i).rank
  data_eq : ∀ m i,∀ hi : IsSuccLimit (pick m i).rank.1,
    (bank m).source i=printedOldPathData P S k z (pick m i) hi ∧
    (bank m).target i=printedOldPathData P S k (fun b=>(F.side b).map (z b))
      ((pick m i).motionImage F.side) hi
  covers : ∀ m d,d∈A → IsSuccLimit d.rank.1 → printedOldPathMode k d=m →
    ∃ i,(pick m i).SameOwner S P k d

namespace PrintedActualBranchBank

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {z : Bool→Diagram (printedDiagramSpec S)}
    {F : P.PhysicalPairMotion S k} {A : Finset (PrintedRawPairSource (a:=a))}

theorem exists_bank (hz : P.PointOwnersDistinct S k z) :
    Nonempty (PrintedActualBranchBank S P k z F A) := by
  choose Q p hp hRank hData hAll using fun m=>printedActualOldPathBank S P k z hz F A m
  exact ⟨⟨Q,p,fun m i=>(hp m i).1,fun m i=>(hp m i).2,hRank,hData,hAll⟩⟩

theorem mode_limit (K : PrintedActualBranchBank S P k z F A) :
    ∀ m i, if m=none then ((K.bank m).rank i).1≤k.1 else k.1<((K.bank m).rank i).1 := by
  intro m i
  rw [K.rank_eq m i]
  by_cases h : (K.pick m i).rank.1≤k.1
  · have hm : m=none := (K.mode m i).symm.trans (ite_eq_left h)
    rw [ite_eq_left hm]
    exact h
  · have hm : m=some (K.pick m i).side := (K.mode m i).symm.trans (ite_eq_right h)
    have hn : m≠none := fun e=>Option.some_ne_none _ (hm.symm.trans e)
    rw [ite_eq_right hn]
    exact lt_of_not_ge h

theorem limit_pick (K : PrintedActualBranchBank S P k z F A) (m : Option Bool) (i : (K.bank m).index) :
    IsSuccLimit (K.pick m i).rank.1 :=
  K.rank_eq m i ▸ (K.bank m).lim i

theorem rung_eq (K : PrintedActualBranchBank S P k z F A) (m : Option Bool)
    (i : (K.bank m).index) (n : ℕ) :
    (K.bank m).rung i n=(scheduleLadder L (K.pick m i).rank (K.limit_pick m i) n).1 := by
  have h (r s : Rank a) (hr : IsSuccLimit r.1) (hs : IsSuccLimit s.1) (e : r=s) :
      (scheduleLadder L r hr n).1=(scheduleLadder L s hs n).1 := by subst s; rfl
  exact h _ _ _ _ (K.rank_eq m i)

theorem prefix_warp (K : PrintedActualBranchBank S P k z F A) (m : Option Bool)
    (i : (K.bank m).index) (n : ℕ) :
    (F.side (printedOldPathModeSide m)).perm ((K.bank m).rung i n) ((K.bank m).src i n)
      = (K.bank m).tgt i n := by
  have h := (printedOldPathData_canonical_rung_map P S k F z (K.pick m i) (K.limit_pick m i) n).symm
  rw [K.mode m i] at h
  unfold PrintedOldPathBank.src PrintedOldPathBank.tgt
  rw [K.rung_eq, K.rank_eq, (K.data_eq m i (K.limit_pick m i)).1,
    (K.data_eq m i (K.limit_pick m i)).2]
  exact h

end PrintedActualBranchBank

/-- The actual prepared seed of a paired finite cylinder. Closing the old
prefixes uses the same provisional complete motion originally chosen from
B; neither the chart nor the old port readings have been modified. -/
structure PrintedActualOldPathSeed {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (z : Bool→Diagram (printedDiagramSpec S)) where
  original : PrintedPacketAnchorFreeze S P k B hB ∅
  branches : PrintedActualBranchBank S P k z (B.installedMotion P S gap k) original.roster
  cutoff : PrintedOldPathJointCut k branches.bank
    (B.occupiedOrdinals ∪ ↑(original.roster.image (fun d=>d.rank.1)))
  frozen : PrintedPacketAnchorFreeze S P k B hB ∅
  containsOriginal : original.roster ⊆ frozen.roster
  noOtherNew : ∀ d∈frozen.roster,d∈original.roster ∨ d.rank.1∈printedOldPathFrozenAll branches.bank cutoff.depth
  occupied : frozen.C.occupiedOrdinals ⊆
    (B.occupiedOrdinals ∪ ↑(original.roster.image (fun d=>d.rank.1))) ∪
      printedOldPathFrozenAll branches.bank cutoff.depth
  prefixStable : ∀ m i n,n<cutoff.depth →
    frozen.C.stableVertex P S k ((branches.bank m).rung i n) (printedOldPathModeSide m)
      ((branches.bank m).src i n) ((branches.bank m).tgt i n)

theorem printedActualOldPathSeed_exists {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PointOwnersDistinct S k z) :
    Nonempty (PrintedActualOldPathSeed S P k gap B hB z) := by
  obtain ⟨F⟩ := printedPreparePacketAnchors S P k B hB ∅
  let M := B.installedMotion P S gap k
  obtain ⟨Q⟩ := PrintedActualBranchBank.exists_bank (F:=M) (A:=F.roster) hz
  let ban : Set Ordinal.{u} := B.occupiedOrdinals ∪ ↑(F.roster.image (fun d=>d.rank.1))
  have hBan : ban.Finite := (B.occupiedOrdinals_finite hB).union (Finset.finite_toSet _)
  obtain ⟨D⟩ := printedOldPath_exists_jointCut S hc gap k Q.bank Q.mode_limit ban hBan
  obtain ⟨C,R,hBC,hFin,hR,hOcc,hNo,hOwn,hS,hPar,hStable,hPrefix⟩ :=
    printedFreezeActualOldPathPrefixes S P k B hB Q.bank D.depth F.roster
      F.closedOwner F.closedSingleton F.closedParent (fun m i n _=>Q.prefix_warp m i n)
  have hAR : F.roster ⊆ R := fun _ h=>hR (Finset.mem_union_left _ h)
  let G : PrintedPacketAnchorFreeze S P k B hB ∅ :=
    ⟨C,hBC,hFin,R,F.contains.trans hAR,hOwn,hS,hPar,hStable⟩
  exact ⟨⟨F,Q,D,G,hAR,hNo,hOcc,hPrefix⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualOldPathSeed_exists


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def PairWindowSpec.selectedPayloadOwners {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (A : Finset (PrintedRawPairSource (a:=a))) :
    Set (range (P.occurrenceOwner S k)) :=
  {j | ∃ d∈A,∃ hr : d.rank.1=0,j=P.chartKey S k (.base d.side d.rank hr d.index)}

theorem PairWindowSpec.selectedPayloadOwners_finite {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (A : Finset (PrintedRawPairSource (a:=a))) : (P.selectedPayloadOwners S k A).Finite := by
  let B : Finset (PrintedRawPairSource (a:=a)) := A.filter fun d=>d.rank.1=0
  let key (d : ↥B) :=
    P.chartKey S k (.base d.val.side d.val.rank (Finset.mem_filter.mp d.2).2 d.val.index)
  have h : P.selectedPayloadOwners S k A=range key := by
    ext j
    constructor
    · rintro ⟨d,hd,hr,rfl⟩
      exact ⟨⟨d,Finset.mem_filter.mpr ⟨hd,hr⟩⟩,rfl⟩
    · rintro ⟨⟨d,hd⟩,rfl⟩
      exact ⟨d,(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2,rfl⟩
  rw [h]
  exact Set.finite_range _

def PairWindowSpec.selectedPayloadSplit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (A : Finset (PrintedRawPairSource (a:=a))) :
    P.ExactPairChart S k ≃ₜ
      (∀ j : P.selectedPayloadOwners S k A,j.val.val.Fibre) ×
      (∀ j : {j : range (P.occurrenceOwner S k) // j ∉ P.selectedPayloadOwners S k A}, j.val.val.Fibre) :=
  Homeomorph.piEquivPiSubtypeProd (· ∈ P.selectedPayloadOwners S k A) (fun j=>j.val.Fibre)

theorem PairWindowSpec.selectedPayloadSplit_same_bottom {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (A : Finset (PrintedRawPairSource (a:=a))) (c d : P.ExactPairChart S k)
    (h : (P.selectedPayloadSplit S k A c).1=(P.selectedPayloadSplit S k A d).1)
    (b : Bool) (r : Rank a) (hr : r.1=0) (i : ℕ) (hi : (⟨b,r,i⟩ : PrintedRawPairSource)∈A) :
    occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b c) (.base b r hr i) =
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b d) (.base b r hr i) := by
  let j := P.chartKey S k (.base b r hr i)
  have hj : j∈P.selectedPayloadOwners S k A := ⟨⟨b,r,i⟩,hi,hr,rfl⟩
  have hRead (w : P.ExactPairChart S k) :
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b w) (.base b r hr i)=w j := by
    exact (P.chartFromCompatible_at S k _ (P.rawPairCompatible_of_chart S k w) (.base b r hr i)).symm.trans
      (congrArg (fun w : P.ExactPairChart S k=>w j)
        ((P.chartRawHomeomorph S k).left_inv w))
  rw [hRead c,hRead d]
  exact congrFun h ⟨j,hj⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.selectedPayloadSplit_same_bottom


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- A dense open requirement remains attainable after holding the
actual old payload vector fixed and preserving finitely many
matched raw readings, including enlarged old path prefixes.
The input is the literal section-density hypothesis, not a
particular code or master corpus. -/
theorem PairWindowSpec.finite_chart_in_payload_section {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    {V : Type v} {Y : Type w} [TopologicalSpace V] [TopologicalSpace Y]
    (H : P.ExactPairChart S k ≃ₜ V×Y) (val : V)
    (U : Set (P.ExactPairChart S k)) (hU : IsOpen U)
    (hD : Dense ((fun p=>H.symm (val,p)) ⁻¹' U))
    (W₀ : Bool→List (PrintedRawFiniteRead L S))
    (c₀ : P.ExactPairChart S k) (hFix : (H c₀).1=val)
    (hOld : ∀ b q,q∈W₀ b→q.targetHolds (P.exactChartDiagram S k b c₀)) :
    ∃ c : P.ExactPairChart S k,
      (H c).1=val ∧ (∀ b q,q∈W₀ b→q.targetHolds (P.exactChartDiagram S k b c)) ∧
      ∃ W : Bool→List (PrintedRawFiniteRead L S),
        (∀ b q,q∈W b→q.targetHolds (P.exactChartDiagram S k b c)) ∧
        ∀ t,(∀ b q,q∈W b→q.targetHolds (P.exactChartDiagram S k b t))→t∈U := by
  let K : Set (P.ExactPairChart S k) :=
    ⋂ b, ⋂ q : PrintedRawFiniteRead L S, ⋂ (_ : q∈W₀ b),
      {c | q.targetHolds (P.exactChartDiagram S k b c)}
  have hK : IsOpen K := by
    change IsOpen (⋂ b, ⋂ q∈({q | q∈W₀ b} : Set (PrintedRawFiniteRead L S)),
      (P.exactChartDiagram S k b) ⁻¹' {c | q.targetHolds c})
    apply isOpen_iInter_of_finite
    intro b
    apply (List.finite_toSet (W₀ b)).isOpen_biInter
    intro q _
    exact q.targetHolds_isClopen.2.preimage (P.exactChartDiagram_continuous S k b)
  let V₀ := (fun p=>H.symm (val,p)) ⁻¹' K
  have hV₀ : IsOpen V₀ := hK.preimage (H.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hN : V₀.Nonempty := by
    refine ⟨(H c₀).2,?_⟩
    have e : (val,(H c₀).2)=H c₀ := Prod.ext hFix.symm rfl
    change H.symm (val,(H c₀).2) ∈ K
    rw [e,Homeomorph.symm_apply_apply]
    simpa only [K,mem_iInter,mem_ofPred_eq] using hOld
  obtain ⟨d,hd,hVd⟩ := hD.inter_open_nonempty V₀ hV₀ hN
  let c := H.symm (val,d)
  refine ⟨c,congrArg Prod.fst (H.apply_symm_apply (val,d)),?_,?_⟩
  · simpa only [V₀,K,mem_preimage,mem_iInter,mem_ofPred_eq,c] using hd
  · exact P.chart_finite_target_tests S k c U hU hVd

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.finite_chart_in_payload_section


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedOldBitValue {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (z : Diagram (printedDiagramSpec S)) (q r : Rank a) (h : q.1+1=r.1) (j m : ℕ) : Bool :=
  occurrenceReadRaw printedRawReaderSpec S r (fun _=>z) (.bit false q r h j m)

def printedOldIncidentTests {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (A : Finset (PrintedRawPairSource (a:=a))) (z : Bool→Diagram (printedDiagramSpec S))
    (b : Bool) : List (PrintedRawFiniteRead L S) :=
  A.toList.flatMap fun u => A.toList.flatMap fun v =>
    if h : u.side=b ∧ v.side=b ∧ u.rank.1+1=v.rank.1 then
      [.bit u.rank v.rank h.2.2 v.index v.index u.index u.index
          (printedOldBitValue (z b) u.rank v.rank h.2.2 v.index u.index)]
    else []

theorem printedOldIncidentTests_hold {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (A : Finset (PrintedRawPairSource (a:=a))) (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) :
    ∀ q,q∈printedOldIncidentTests A z b→q.targetHolds (z b) := by
  intro q h
  obtain ⟨u,_,hw⟩ := List.mem_flatMap.mp h
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hw
  split_ifs at hv with he
  · have eq := List.mem_singleton.mp hv
    subst q
    rfl
  · exact (List.not_mem_nil hv).elim

/-- Freezing the previously matched incidences is a finite test
even if the ordinal schedule has arbitrary countable length. -/
theorem printedOldIncidentTests_complete {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (A : Finset (PrintedRawPairSource (a:=a))) (z w : Bool→Diagram (printedDiagramSpec S))
    (h : ∀ b q,q∈printedOldIncidentTests A z b→q.targetHolds (w b)) :
    ∀ (b : Bool) (q r : Rank a) (hr : q.1+1=r.1) (j m : ℕ),
      (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈A →
      (⟨b,q,m⟩ : PrintedRawPairSource (a:=a))∈A →
      printedOldBitValue (w b) q r hr j m=printedOldBitValue (z b) q r hr j m := by
  intro b q r hr j m hj hm
  apply h b (.bit q r hr j j m m (printedOldBitValue (z b) q r hr j m))
  apply List.mem_flatMap.mpr
  refine ⟨⟨b,q,m⟩,Finset.mem_toList.mpr hm,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨b,r,j⟩,Finset.mem_toList.mpr hj,?_⟩
  rw [dite_eq_left ⟨rfl,rfl,hr⟩]
  exact List.mem_cons_self

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOldIncidentTests_complete


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedOldPathValue {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (z : Diagram (printedDiagramSpec S)) (r : Rank a) (h : IsSuccLimit r.1) (j n : ℕ) : ℕ :=
  prefixRead n (S.words r n)
    (occurrenceReadRaw printedRawReaderSpec S r (fun _=>z) (.path false r h j))

def printedOldPathTests {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (A : Finset (PrintedRawPairSource (a:=a))) (z : Bool→Diagram (printedDiagramSpec S))
    (depth : Rank a→ℕ) (b : Bool) : List (PrintedRawFiniteRead L S) :=
  A.toList.flatMap fun d =>
    if h : d.side=b ∧ IsSuccLimit d.rank.1 then
      (List.range (depth d.rank)).map fun n =>
        .path d.rank h.2 d.index d.index n
          (printedOldPathValue (z b) d.rank h.2 d.index n)
          (printedOldPathValue (z b) d.rank h.2 d.index n)
    else []

theorem printedOldPathTests_hold {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (A : Finset (PrintedRawPairSource (a:=a))) (z : Bool→Diagram (printedDiagramSpec S))
    (depth : Rank a→ℕ) (b : Bool) :
    ∀ q,q∈printedOldPathTests A z depth b→q.targetHolds (z b) := by
  intro q h
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp h
  split_ifs at hu with h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    rfl
  · exact (List.not_mem_nil hu).elim

theorem printedOldPathTests_complete {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (A : Finset (PrintedRawPairSource (a:=a))) (z w : Bool→Diagram (printedDiagramSpec S))
    (depth : Rank a→ℕ)
    (h : ∀ b q,q∈printedOldPathTests A z depth b→q.targetHolds (w b)) :
    ∀ (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (j n : ℕ),
      (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈A → n<depth r →
      printedOldPathValue (w b) r hr j n=printedOldPathValue (z b) r hr j n := by
  intro b r hr j n hj hn
  apply h b (.path r hr j j n (printedOldPathValue (z b) r hr j n)
    (printedOldPathValue (z b) r hr j n))
  apply List.mem_flatMap.mpr
  refine ⟨⟨b,r,j⟩,Finset.mem_toList.mpr hj,?_⟩
  rw [dite_eq_left ⟨rfl,hr⟩]
  exact List.mem_map_of_mem (List.mem_range.mpr hn)

/-- Once actual old payloads and the finite old bit/path tests
are fixed, every W-test already completed on the old roster is
true of the temporary source. Bounding relevant path depths
is a separate and explicit rung-cutoff hypothesis. -/
theorem printedOldFiniteReads_transfer {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (A : Finset (PrintedRawPairSource (a:=a)))
    (z w : Bool→Diagram (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (depth : Rank a→ℕ)
    (hBase : ∀ (b : Bool) (r : Rank a) (hr : r.1=0) (j : ℕ),
      (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈A →
      occurrenceReadRaw printedRawReaderSpec S r (fun _=>z b) (.base false r hr j)=
        occurrenceReadRaw printedRawReaderSpec S r (fun _=>w b) (.base false r hr j))
    (hBits : ∀ b q,q∈printedOldIncidentTests A z b→q.targetHolds (w b))
    (hPaths : ∀ b q,q∈printedOldPathTests A z depth b→q.targetHolds (w b))
    (hCut : ∀ (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) j n i u m,
      (.path r hr i j n u m : PrintedRawFiniteRead L S)∈W b →
      (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈A →
      (⟨b,(scheduleLadder L r hr n).1,m⟩ : PrintedRawPairSource (a:=a))∈A → n<depth r)
    (hW : ∀ b q,q∈W b→q.targetHolds (w b)) :
    ∀ b q,q∈W b → (∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource (a:=a))∈A) →
      q.targetHolds (z b) := by
  intro b p hp hc
  have H := hW b p hp
  cases p with
  | base r hr i j n b' =>
    change occurrenceReadRaw printedRawReaderSpec S r (fun _=>z b) (.base false r hr j) n=b'
    rw [hBase b r hr j (hc (r,j) (by simp [PrintedRawFiniteRead.targetSlots]))]
    exact H
  | bit q r hr i j u m b' =>
    change printedOldBitValue (z b) q r hr j m=b'
    rw [←printedOldIncidentTests_complete A z w hBits b q r hr j m
      (hc (r,j) (by simp [PrintedRawFiniteRead.targetSlots]))
      (hc (q,m) (by simp [PrintedRawFiniteRead.targetSlots]))]
    exact H
  | path r hr i j n u m =>
    have he := hc (r,j) (by simp [PrintedRawFiniteRead.targetSlots])
    have hv := hc ((scheduleLadder L r hr n).1,m) (by simp [PrintedRawFiniteRead.targetSlots])
    change printedOldPathValue (z b) r hr j n=m
    rw [←printedOldPathTests_complete A z w depth hPaths b r hr j n he
      (hCut b r hr j n i u m hp he hv)]
    exact H

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOldFiniteReads_transfer



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

namespace PrintedActualOldPathSeed

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {z : Bool→Diagram (printedDiagramSpec S)}

def temporary (b : Bool) : Diagram (printedDiagramSpec S) :=
  (B.installedReindex P S k b).map (z b)

def temporaryChart : P.ExactPairChart S k :=
  P.chartFromCompatible S k (temporary (P:=P) (k:=k) (B:=B) (z:=z))

theorem temporaryChart_reads (gap : PrintedWidthTwo (L:=L) a)
    (hZ : P.PhysicalPairCompatible S k z) (b : Bool) :
    P.exactChartDiagram S k b (temporaryChart (P:=P) (k:=k) (B:=B) (z:=z)) =
      temporary (P:=P) (k:=k) (B:=B) (z:=z) b :=
  P.chartFromCompatible_reads S k _ ((B.installedMotion P S gap k).keeps_chart z hZ) b

def preservedTests (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (b : Bool) : List (PrintedRawFiniteRead L S) :=
  printedOldIncidentTests Z.frozen.targetRoster (temporary (P:=P) (k:=k) (B:=B) (z:=z)) b ++
    printedOldPathTests Z.frozen.targetRoster (temporary (P:=P) (k:=k) (B:=B) (z:=z)) (fun _=>Z.cutoff.depth) b

theorem preservedTests_hold (Z : PrintedActualOldPathSeed S P k gap B hB z) (b : Bool)
    (q : PrintedRawFiniteRead L S) (hq : q∈Z.preservedTests b) :
    q.targetHolds (temporary (P:=P) (k:=k) (B:=B) (z:=z) b) := by
  rcases List.mem_append.mp hq with h|h
  · exact printedOldIncidentTests_hold Z.frozen.targetRoster _ b q h
  · exact printedOldPathTests_hold Z.frozen.targetRoster _ _ b q h

def continuation (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (m : Option Bool) (i : (Z.branches.bank m).index) : ℕ→ℕ :=
  printedOldPathData P S k (fun b=>P.exactChartDiagram S k b c)
    ((Z.branches.pick m i).motionImage (B.installedReindex P S k)) (Z.branches.limit_pick m i)

theorem continuation_agrees (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k)
    (hC : ∀ b q,q∈Z.preservedTests b → q.targetHolds (P.exactChartDiagram S k b c))
    (m : Option Bool) (i : (Z.branches.bank m).index) (n : ℕ) (hn : n<Z.cutoff.depth) :
    prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)=
      (Z.branches.bank m).tgt i n := by
  let e := (Z.branches.pick m i).motionImage (B.installedReindex P S k)
  have hMem : e∈Z.frozen.targetRoster :=
    Finset.mem_image.mpr ⟨Z.branches.pick m i,Z.containsOriginal (Z.branches.old m i),rfl⟩
  have h :=
    printedOldPathTests_complete Z.frozen.targetRoster (temporary (P:=P) (k:=k) (B:=B) (z:=z))
      (fun b=>P.exactChartDiagram S k b c) (fun _=>Z.cutoff.depth)
      (fun b q hq=>hC b q (List.mem_append_right _ hq)) e.side e.rank (Z.branches.limit_pick m i)
      e.index n hMem hn
  unfold PrintedOldPathBank.tgt
  rw [Z.branches.rank_eq m i,(Z.branches.data_eq m i (Z.branches.limit_pick m i)).2]
  exact h

theorem exists_center (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (hZ : P.PhysicalPairCompatible S k z)
    (U : Set (P.ExactPairChart S k)) (hU : IsOpen U)
    (hDensity : Dense ((fun q=>(P.selectedPayloadSplit S k Z.frozen.targetRoster).symm
      (((P.selectedPayloadSplit S k Z.frozen.targetRoster) (temporaryChart (P:=P) (k:=k) (B:=B) (z:=z))).1,q)) ⁻¹' U)) :
    ∃ (c : P.ExactPairChart S k) (W : Bool→List (PrintedRawFiniteRead L S)),
      ((P.selectedPayloadSplit S k Z.frozen.targetRoster) c).1 =
        ((P.selectedPayloadSplit S k Z.frozen.targetRoster) (temporaryChart (P:=P) (k:=k) (B:=B) (z:=z))).1 ∧
      (∀ b q,q∈Z.preservedTests b → q.targetHolds (P.exactChartDiagram S k b c)) ∧
      (∀ b q,q∈W b → q.targetHolds (P.exactChartDiagram S k b c)) ∧
      (∀ t,(∀ b q,q∈W b → q.targetHolds (P.exactChartDiagram S k b t))→t∈U) ∧
      ∀ m i n,n<Z.cutoff.depth →
        prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)=
          (Z.branches.bank m).tgt i n := by
  let H := P.selectedPayloadSplit S k Z.frozen.targetRoster
  let c₀ := temporaryChart (P:=P) (k:=k) (B:=B) (z:=z)
  have hOld : ∀ b q,q∈Z.preservedTests b → q.targetHolds (P.exactChartDiagram S k b c₀) := by
    intro b q hq
    rw [temporaryChart_reads gap hZ b]
    exact Z.preservedTests_hold b q hq
  obtain ⟨c,hC,hKeep,W,hW,hInside⟩ :=
    P.finite_chart_in_payload_section S k H (H c₀).1 U hU hDensity Z.preservedTests c₀ rfl hOld
  exact ⟨c,W,hC,hKeep,hW,hInside,fun m i n hn=>Z.continuation_agrees c hKeep m i n hn⟩

end PrintedActualOldPathSeed
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualOldPathSeed.exists_center


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace PrintedActualOldPathSeed
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite} {z : Bool→Diagram (printedDiagramSpec S)}

/-- Finish the old paths first. A common depth at least as long as the
requested words is allowed, so no data-dependent choice of a longest request
per physical owner is required. All additional matches remain nonincident. -/
theorem installContinuations (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k)
    (hFix : ∀ m i n,n<Z.cutoff.depth →
      prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)=
        (Z.branches.bank m).tgt i n)
    (top : ℕ) :
    ∃ C : TypedPairFinitePackets a, C.Includes Z.frozen.C ∧ C.facts.Finite ∧
      ∀ m i n,n≤top → ∀ b, (m=none ∨ m=some b) →
        C.stableVertex P S k ((Z.branches.bank m).rung i n) b ((Z.branches.bank m).src i n)
          (prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)) := by
  let K := Z.branches.bank
  let lo := Z.cutoff.depth
  let old := fun m r i j=>∃ w n,n<lo ∧ (K m).rung w n=r ∧ (K m).src w n=i ∧ (K m).tgt w n=j
  have hOld : ∀ m (r : Rank a) i j,old m r i j →
      r.1∈ (B.occupiedOrdinals ∪ ↑(Z.original.roster.image (fun d=>d.rank.1))) ∪
        printedOldPathFrozenAll K lo := by
    rintro m _ _ _ ⟨w,n,hn,rfl,_,_⟩
    exact Or.inr ⟨m,w,n,hn,rfl⟩
  have hs : ∀ m r i j,old m r i j →
      Z.frozen.C.stableVertex P S k r (printedOldPathModeSide m) i j := by
    rintro m _ _ _ ⟨w,n,hn,rfl,rfl,rfl⟩
    exact Z.prefixStable m w n hn
  obtain ⟨C,hCZ,hC,hForce⟩ := Z.cutoff.installRetarget (P:=P) (Z.continuation c)
    hFix (fun _ _=>top) Z.frozen.C Z.frozen.finite old Z.occupied hOld hs
    (fun m i n hn=>⟨i,n,by omega,rfl,rfl,rfl⟩)
  refine ⟨C,hCZ,hC,?_⟩
  intro m i n hTop b hSide
  let r := (K m).rung i n
  let s := (K m).src i n
  let t := prefixRead n (S.words ((K m).rank i) n) (Z.continuation c m i)
  have hCanonical : C.stableVertex P S k r (printedOldPathModeSide m) s t := by
    by_cases hn : n<lo
    · have ht : t=(K m).tgt i n := hFix m i n hn
      rw [ht]
      exact Z.frozen.C.stableVertex_mono C hCZ P S k r _ s _ (Z.prefixStable m i n hn)
    · exact hForce m r s t ⟨i,n,le_of_not_gt hn,hTop,rfl,rfl,rfl⟩
  intro E hE
  rcases hSide with h|h
  · have hm := Z.branches.mode_limit m i
    rw [ite_eq_left h] at hm
    have hr : r.1<k.1 := (scheduleLadder L ((K m).rank i) ((K m).lim i) n).2.trans_le hm
    have hCan := hCanonical E hE
    rw [h] at hCan
    cases b
    · exact hCan
    · rw [←E.installedReindex_prefix P S k r hr]
      exact hCan
  · have hb : printedOldPathModeSide m=b := by simp [printedOldPathModeSide,h]
    simpa only [hb] using hCanonical E hE

end PrintedActualOldPathSeed
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualOldPathSeed.installContinuations


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

namespace PrintedActualOldPathSeed
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite} {z : Bool→Diagram (printedDiagramSpec S)}

theorem frozen_rank_successor (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (r : Ordinal.{u}) (hr : r∈printedOldPathFrozenAll Z.branches.bank Z.cutoff.depth) :
    ∃ q,q+1=r := by
  obtain ⟨m,i,n,_,rfl⟩ := hr
  exact S.successors _ ((Z.branches.bank m).lim i) n

theorem sourceLimit_old (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈Z.frozen.roster) (hl : IsSuccLimit d.rank.1) :
    d∈Z.original.roster := by
  rcases Z.noOtherNew d hd with h|h
  · exact h
  · obtain ⟨q,hq⟩ := Z.frozen_rank_successor _ h
    exact (hl.succ_ne q (by simpa only [Order.succ_eq_add_one] using hq)).elim

/-- On every old actual limit slot, the retargeted motion now reads the
desired center on every required word, even if this slot was not chosen as
the representative of its physical owner. -/
theorem continuedOldPath_reads (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (hz : P.PhysicalPairCompatible S k z)
    (c : P.ExactPairChart S k) (C : TypedPairFinitePackets a) (hCZ : C.Includes Z.frozen.C)
    (top : ℕ)
    (hInstall : ∀ m i n,n≤top → ∀ b,(m=none ∨ m=some b) →
        C.stableVertex P S k ((Z.branches.bank m).rung i n) b ((Z.branches.bank m).src i n)
          (prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)))
    (d : PrintedRawPairSource (a:=a)) (hd : d∈Z.frozen.roster)
    (hl : IsSuccLimit d.rank.1) (n : ℕ) (hn : n≤top) :
    prefixRead n (S.words d.rank n) (printedOldPathData P S k
      (fun b=>(C.installedReindex P S k b).map (z b)) (d.motionImage (B.installedReindex P S k)) hl)=
    prefixRead n (S.words d.rank n) (printedOldPathData P S k
      (fun b=>P.exactChartDiagram S k b c) (d.motionImage (B.installedReindex P S k)) hl) := by
  let m := printedOldPathMode k d
  let Q := Z.branches
  obtain ⟨i,hI⟩ := Q.covers m d (Z.sourceLimit_old d hd hl) hl rfl
  let p := Q.pick m i
  let hp := Q.limit_pick m i
  have hsame : p.SameOwner S P k d := hI
  let M := B.installedMotion P S gap k
  have hTgt : (p.motionImage M.side).SameOwner S P k (d.motionImage M.side) := by
    obtain ⟨hr,ho⟩ := hsame
    refine ⟨hr,?_⟩
    change P.vertexOwner S k p.rank p.side ((M.side p.side).perm p.rank p.index)=
      P.vertexOwner S k d.rank d.side ((M.side d.side).perm d.rank d.index)
    rw [←hr]
    apply (M.vertex p.rank p.side d.side p.index d.index).2
    rw [←hr] at ho
    exact ho
  have hSrc := printedOldPathData_eq_of_owner P S k z hz p d hp hl hsame
  have hCenter := printedOldPathData_eq_of_owner P S k (fun b=>P.exactChartDiagram S k b c)
    (P.rawPairCompatible_of_chart S k c) (p.motionImage M.side) (d.motionImage M.side) hp hl hTgt
  have hMode : m=none ∨ m=some d.side := by
    by_cases he : d.rank.1≤k.1
    · exact Or.inl (ite_eq_left he)
    · exact Or.inr (ite_eq_right he)
  have hPair := hInstall m i n hn d.side hMode C (fun _=>Finset.Subset.refl _)
  have hRank : (Q.bank m).rank i=d.rank := (Q.rank_eq m i).trans hsame.1
  have hRung : (Q.bank m).rung i n=(scheduleLadder L d.rank hl n).1 := by
    have std (r t : Rank a) (hr : IsSuccLimit r.1) (ht : IsSuccLimit t.1) (e : r=t) :
        (scheduleLadder L r hr n).1=(scheduleLadder L t ht n).1 := by subst t; rfl
    exact std _ _ _ _ hRank
  change (C.installedReindex P S k d.side).perm ((Q.bank m).rung i n) ((Q.bank m).src i n)=
    prefixRead n (S.words ((Q.bank m).rank i) n)
      (printedOldPathData P S k (fun b=>P.exactChartDiagram S k b c) (p.motionImage M.side) hp) at hPair
  rw [hRung,PrintedOldPathBank.src,hRank,(Q.data_eq m i hp).1,hSrc,hCenter] at hPair
  have ht := Z.frozen.stable d hd C hCZ
  have h := printedOldPathData_prefix_map P S k (C.installedReindex P S k) z d hl n
  change prefixRead n (S.words d.rank n)
      (printedOldPathData P S k (fun b=>(C.installedReindex P S k b).map (z b))
        ⟨d.side,d.rank,(C.installedReindex P S k d.side).perm d.rank d.index⟩ hl)=_ at h
  rw [ht] at h
  exact h.trans hPair

end PrintedActualOldPathSeed
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualOldPathSeed.continuedOldPath_reads
