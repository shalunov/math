import IUPrintedChronologicalVertexDispatchFused
import IUPrintedActualMasterOrdinaryScoreFamilyStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

private theorem same_index_score_of_nodup (w : List (ℕ×Bool))
    (h : (w.map Prod.fst).Nodup) (i j : ℕ×Bool) (hi : i∈w) (hj : j∈w)
    (he : i.1=j.1) : i.2=j.2 :=
  congrArg Prod.snd ((List.inj_on_of_nodup_map h) hi hj he)

theorem ordinaryIncoming_of_rawList {q r : Rank a} (h : q.1+1=r.1)
    (w : List (ℕ×Bool)) (hn : (w.map Prod.fst).Nodup) :
    ∃ (L : Finset (OrdinaryIncoming r×ℕ)) (v : L→Bool),
      ∀ e∈w, ∃ he : (⟨q,h⟩,e.1)∈L,v ⟨(⟨q,h⟩,e.1),he⟩=e.2 := by
  apply IndependentMatching.descendFiniteProbes w
    (fun i : ℕ×Bool=>((⟨q,h⟩ : OrdinaryIncoming r),i.1)) Prod.snd
  intro i hi j hj he
  exact same_index_score_of_nodup w hn i j hi hj (congrArg Prod.snd he)

theorem ordinaryOutgoing_of_rawLists (r : Rank a)
    (w : ∀ t : Rank a,r.1+1=t.1→List (ℕ×Bool))
    (hn : ∀ t ht,((w t ht).map Prod.fst).Nodup) :
    ∃ (U : Finset (OrdinaryOutgoing r×ℕ)) (v : U→Bool),
      ∀ t (ht : r.1+1=t.1) e,e∈w t ht →
        ∃ he : (⟨t,ht⟩,e.1)∈U,v ⟨(⟨t,ht⟩,e.1),he⟩=e.2 := by
  by_cases H : r.1+1<a
  · let t₀ : Rank a := ⟨r.1+1,H⟩
    obtain ⟨U,v,hv⟩ := IndependentMatching.descendFiniteProbes (w t₀ rfl)
      (fun i : ℕ×Bool=>((⟨t₀,rfl⟩ : OrdinaryOutgoing r),i.1)) Prod.snd (by
        intro i hi j hj he
        exact same_index_score_of_nodup _ (hn t₀ rfl) i j hi hj (congrArg Prod.snd he))
    refine ⟨U,v,fun t ht e he=>?_⟩
    have hT : t=t₀ := Subtype.ext ht.symm
    subst t
    exact hv e he
  · refine ⟨∅,fun i=>False.elim (Finset.notMem_empty _ i.2),fun t ht _ _=>?_⟩
    exact (H (ht.trans_lt t.2)).elim

abbrev ActualAdjacentSideOrdinaryAt (M : ActualMasterBank U S k)
    (l b : Bool) (r : Rank a) : Prop :=
  ∀ (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : Finset ℕ),
    ∃ i∉N,
      (actualPairRankPosition S (U.endpointPair l) k r b i).1=p ∧
      U.OrdinaryVertexRealizes S k M l b F i

theorem actualAdjacentSideOrdinary_of_banks
    (M : ActualMasterBank U S k)
    (rest : ∀ (r : Rank a) (hr : k.1+2<r.1) (l b : Bool)
      (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N,U.OrdinaryVertexRealizes S k M l b F (U.ordinaryPhysicalVertexTrial S k hr l b p n))
    (next : ∀ (r : Rank a) (hr : r.1=k.1+2) (l b : Bool) (h : U.IsOrdinaryNextLeg l b)
      (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N,U.OrdinaryVertexRealizes S k M l b F (U.nextOrdinaryVertexTrial S k hr l b h p n))
    (l b : Bool) (r : Rank a) (hr : k.1<r.1) (hOrd : IsPairedOrdinaryRank (U.endpointPair l) k r b) :
    ActualAdjacentSideOrdinaryAt M l b r := by
  intro p F D
  rcases hOrd with hbad|⟨hr',hNo⟩
  · exact (hr.asymm hbad).elim
  rcases eq_or_lt_of_le (show k.1+2≤r.1 from by
    rw [←one_add_one_eq_two,←add_assoc]
    exact add_one_le_iff.mpr hr') with h2|h2
  · have hLeg : U.IsOrdinaryNextLeg l b := by
      by_cases h : b=l
      · subst b
        exact Or.inr (Bool.eq_false_iff.mpr (fun he=>hNo ⟨h2.symm,he⟩))
      · exact Or.inl h
    let g := U.nextOrdinaryVertexTrial S k h2.symm l b hLeg p
    obtain ⟨n,hn,hg⟩ := IndependentMatching.trialBeyondFinite
      (U.nextOrdinaryVertexTrial_injective S k h2.symm l b hLeg p) D
      (fun n=> U.OrdinaryVertexRealizes S k M l b F (g n)) (next r h2.symm l b hLeg p F)
    exact ⟨g n,hn,(NodeChart.pairPosition_parentSlot _ _ _).trans
      (U.nextOrdinaryVertexTrial_parentSlot S k h2.symm l b hLeg p n),hg⟩
  · let g := U.ordinaryPhysicalVertexTrial S k h2 l b p
    obtain ⟨n,hn,hg⟩ := IndependentMatching.trialBeyondFinite
      (U.ordinaryPhysicalVertexTrial_injective S k h2 l b p) D
      (fun n=> U.OrdinaryVertexRealizes S k M l b F (g n)) (rest r h2 l b p F)
    exact ⟨g n,hn,(NodeChart.pairPosition_parentSlot _ _ _).trans
      (U.ordinaryPhysicalVertexTrial_parentSlot S k h2 l b p n),hg⟩

theorem adjacentSideSuccessor_of_physicalTrials (M : ActualMasterBank U S k) (l : Bool)
    (bank : ∀ b r,k.1<r.1→IsPairedOrdinaryRank (U.endpointPair l) k r b →
      ActualAdjacentSideOrdinaryAt M l b r) :
    PrintedSideOrdinarySuccessorExtension S (U.endpointPair l) k (M.adjacentDiagram l)
      (fun _=>printedIdReindexing (printedDiagramSpec S)) := by
  intro b q r h hr hOrd p lo hi hlo hhi D
  obtain ⟨L,v,hL⟩ := ordinaryIncoming_of_rawList h lo hlo
  obtain ⟨R,w,hR⟩ := ordinaryOutgoing_of_rawLists r hi hhi
  let F : OrdinaryVertexPattern r := ⟨L,v,R,w,none⟩
  obtain ⟨i,hD,hp,hIn,hOut,_⟩ := bank b r hr hOrd p F D
  refine ⟨i,hD,hp,?_,?_⟩
  · intro e he
    obtain ⟨s,hs⟩ := hL e he
    exact (M.adjacent_rawBit q r h l b i e.1).trans ((hIn ⟨(⟨q,h⟩,e.1),s⟩).trans hs)
  · intro t ht e he
    obtain ⟨s,hs⟩ := hR t ht e he
    exact (M.adjacent_rawBit r t ht l b e.1 i).trans ((hOut ⟨(⟨t,ht⟩,e.1),s⟩).trans hs)

theorem adjacentSideLimit_of_physicalTrials (M : ActualMasterBank U S k) (l : Bool)
    (bank : ∀ b r,k.1<r.1→IsPairedOrdinaryRank (U.endpointPair l) k r b →
      ActualAdjacentSideOrdinaryAt M l b r) :
    PrintedSideOrdinaryLimitExtension S (U.endpointPair l) k (M.adjacentDiagram l) := by
  intro b r hr hlt hOrd word hi hhi D
  obtain ⟨R,w,hR⟩ := ordinaryOutgoing_of_rawLists r hi hhi
  let F : OrdinaryVertexPattern r := ⟨∅,fun i=>False.elim (Finset.notMem_empty _ i.2),R,w,some (⟨hr⟩,word)⟩
  let p := (scheduleNode S r).parentSlot 0
  obtain ⟨i,hD,_,_,hOut,hPath⟩ := bank b r hlt hOrd p F D
  refine ⟨i,hD,?_,?_⟩
  · have hPath := hPath ⟨(⟨hr⟩,word),by simp [F]⟩
    intro n hn
    have hw : U.actualSitePathWarp S k r hr (l,b,i)
        (M (.path r hr (Quot.mk _ (l,b,i))))=M.readFields.rawPath r hr l b i := by
      cases l <;> cases b <;> rfl
    have hRead := congrFun ((M.adjacent_rawPath r hr l b i).trans hw) n
    exact hRead.trans (hPath ⟨n,hn⟩)
  · intro t ht e he
    obtain ⟨s,hs⟩ := hR t ht e he
    exact (M.adjacent_rawBit r t ht l b e.1 i).trans ((hOut ⟨(⟨t,ht⟩,e.1),s⟩).trans hs)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualAdjacentSideOrdinary_of_banks
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.adjacentSideSuccessor_of_physicalTrials
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.adjacentSideLimit_of_physicalTrials


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

namespace CommonMiddleWindow
open PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

/-- A free master bank provides every ordinary chronological trial
in either of its actual adjacent charts. This statement has no
assumption on an arbitrary normalized corpus and does not use the
within-class member dispatchers. -/
theorem ActualMasterTrialBanks.literalOrdinaryTrials (M : ActualMasterBank U S k)
    (banks : ActualMasterTrialBanks M) (gap : PrintedWidthTwo (L:=L) a) (l : Bool)
    {B : TypedPairFinitePackets a} {V : Set ((U.endpointPair l).ExactPairChart S k)}
    (T : PrintedPairedChronologicalBlueprint S (U.endpointPair l) k (M.adjacentDiagram l) B V) :
    T.LiteralOrdinaryTrials := by
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  have hSide : ∀ b r,k.1<r.1→IsPairedOrdinaryRank (U.endpointPair l) k r b →
      ActualAdjacentSideOrdinaryAt M l b r :=
    actualAdjacentSideOrdinary_of_banks M banks.rest banks.nextOrdinary l
  constructor
  · intro n C r hr j _ _
    exact C.actual_sharedPrefix_provides_scores M l hF T.center r j hr T.centerReads
      (C.packet.prospectiveParent (U.endpointPair l) S k r false j)
      (banks.beforeSplit r hr l false _)
  · intro n C J _ hCom hO _
    have hOwner (b c : Bool) :
        (U.endpointPair l).vertexOwner S k k b (J b)=(U.endpointPair l).vertexOwner S k k c (J c) := by
      cases b <;> cases c
      · rfl
      · exact hO
      · exact hO.symm
      · rfl
    exact C.actual_commonSplit_provides_scores M l gap hF T.center J hOwner hCom T.centerReads
      (C.packet.prospectiveParent (U.endpointPair l) S k k false (J false)) banks.split
  · intro n C b j m hm _ _
    have hPriv : (U.endpointPair l).privatePart b=true := by
      have h := ((U.endpointPair l).splitDigitRaw S k b j).2
      rw [hm] at h
      exact h
    exact C.actual_privateSplit_provides_scores M l hF T.center b j hPriv (T.centerReads b)
      (C.packet.prospectiveParent (U.endpointPair l) S k k b j) banks.split
  · exact adjacentSideSuccessor_of_physicalTrials M l hSide
  · exact adjacentSideLimit_of_physicalTrials M l hSide

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ActualMasterTrialBanks.literalOrdinaryTrials
