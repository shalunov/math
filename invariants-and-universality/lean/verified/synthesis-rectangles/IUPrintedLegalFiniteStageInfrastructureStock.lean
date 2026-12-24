import IUPrintedCorpusPairedCommonSuccessorStock
import IUPrintedFiniteTypedRosterStock
universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def TypedPairFinitePackets.stableVertex {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (s : Bool) (i j : ℕ) : Prop :=
  ∀ C : TypedPairFinitePackets a, C.Includes B → (C.installedReindex P S k s).perm r i=j

theorem TypedPairFinitePackets.stableVertex_mono {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B C : TypedPairFinitePackets a) (hC : C.Includes B) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i j : ℕ)
    (h : B.stableVertex P S k r s i j) : C.stableVertex P S k r s i j :=
  fun D hd => h D (TypedPairFinitePackets.includes_trans hC hd)

theorem TypedPairFinitePackets.parentKey_of_stableParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B D : TypedPairFinitePackets a) (hDB : D.Includes B) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent i) (p.parent j)) :
    pairRawParentKey P S k r s ((D.installedReindex P S k s).perm r i)=pairRawParentKey P S k r s j := by
  cases hp : (scheduleNode S r).parent with
  | none =>
    unfold pairRawParentKey
    simp only [actualPairRankPosition,NodeChart.pairPosition_parentSlot]
    exact printedNodePhysicalParent_none _ hp _ _
  | some p =>
    have hs : parentSpec ((printedDiagramSpec S).shape r)=some p := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hp
    unfold pairRawParentKey
    rw [actualPairRankPosition_parent S P k r s p hs,
        actualPairRankPosition_parent S P k r s p hs,
        (D.installedReindex P S k s).parent r p hs]
    exact hParent p hp D hDB

/-- One newly installed local child has its actual global slot as
soon as its physical parent was already installed. This holds in
every extension of the packet, also at class, split and limit ranks.
-/
theorem TypedPairFinitePackets.stableVertex_of_local {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (s : Bool) (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent i) (p.parent j))
    (hChild : B.legalLocalGraph P k r s (pairRawParentKey P S k r s i)
      (actualPairRankPosition S P k r s i).2 (actualPairRankPosition S P k r s j).2) :
    B.stableVertex P S k r s i j := by
  intro D hDB
  apply (actualPairRankPosition S P k r s).injective
  apply Prod.ext
  · exact (scheduleNode S r).physicalParentCode.injective
      (B.parentKey_of_stableParent D hDB P S k r s i j hParent)
  · rw [D.installedReindex_child]
    exact D.legalLocalGraph_matches P k r s _ _ _ (legalLocalGraph_mono hDB _ _ _ _ _ _ _ hChild)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableVertex_of_local

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem PrintedRawPairSource.finiteAncestors {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (s : Bool) (r : Rank a) (i : ℕ) :
    ∃ Q : List (PrintedRawPairSource (a:=a)),
      (⟨s,r,i⟩ : PrintedRawPairSource)∈Q ∧
      ∀ d∈Q, ∀ p : ParentSpec d.rank,
        (scheduleNode S d.rank).parent=some p → ⟨d.side,p.rank.1,p.parent d.index⟩∈Q := by
  revert i
  induction r using (InvImage.wf (fun r : Rank a=>r.1) (wellFounded_lt (α:=Ordinal.{u}))).induction with
  | h r ih =>
    intro i
    let d : PrintedRawPairSource (a:=a) := ⟨s,r,i⟩
    cases hp : (scheduleNode S r).parent with
    | none =>
      refine ⟨[d],List.mem_cons_self ..,?_⟩
      intro x hx p hp'
      have he : x=d := by simpa using hx
      subst x
      change (scheduleNode S r).parent=some p at hp'
      rw [hp] at hp'
      cases hp'
    | some p =>
      obtain ⟨Q,hQ,hC⟩ := ih p.rank.1 p.rank.2 (p.parent i)
      refine ⟨d::Q,List.mem_cons_self ..,?_⟩
      intro x hx q hq
      rcases List.mem_cons.mp hx with rfl|hx
      · change (scheduleNode S r).parent=some q at hq
        have h := Option.some.inj (hp.symm.trans hq)
        cases h
        exact List.mem_cons_of_mem _ hQ
      · exact List.mem_cons_of_mem _ (hC x hx q hq)

theorem TypedPairFinitePackets.coverSourceVertex {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hf : B.facts.Finite) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (i : ℕ) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ ∃ j,C.stableVertex P S k r s i j := by
  obtain ⟨Q,hQ,hP⟩ := PrintedRawPairSource.finiteAncestors S s r i
  obtain ⟨C,hBC,hCF,hC⟩ := B.freezeTemporaryRawRoster_finite S P k hf Q hP
  exact ⟨C,hBC,hCF,(B.installedReindex P S k s).perm r i,fun D hDC=>hC D hDC ⟨s,r,i⟩ hQ⟩

theorem TypedPairFinitePackets.coverTargetVertex {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hf : B.facts.Finite) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (s : Bool) (j : ℕ) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ ∃ i,C.stableVertex P S k r s i j := by
  let i := ((B.installedReindex P S k s).perm r).symm j
  obtain ⟨Q,hQ,hP⟩ := PrintedRawPairSource.finiteAncestors S s r i
  obtain ⟨C,hBC,hCF,hC⟩ := B.freezeTemporaryRawRoster_finite S P k hf Q hP
  exact ⟨C,hBC,hCF,i,fun D hDC=>(hC D hDC ⟨s,r,i⟩ hQ).trans (Equiv.apply_symm_apply _ _)⟩

instance printedRawPairSource_countable {a : Ordinal.{u}} [Countable (Rank a)] :
    Countable (PrintedRawPairSource (a:=a)) := by
  let f : PrintedRawPairSource (a:=a) → Bool×Rank a×ℕ := fun d=>(d.side,d.rank,d.index)
  apply Function.Injective.countable (f:=f)
  rintro ⟨s,r,i⟩ ⟨t,q,j⟩ h
  change (s,r,i)=(t,q,j) at h
  obtain ⟨rfl,hq⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
  rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.coverSourceVertex
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.coverTargetVertex

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

structure PrintedPairedMotionRun {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) where
  packet : ℕ→TypedPairFinitePackets a
  includes : ∀ n m, n≤m → (packet m).Includes (packet n)
  source : ∀ s r i, ∃ n j,(packet n).stableVertex P S k r s i j
  target : ∀ s r j, ∃ n i,(packet n).stableVertex P S k r s i j

namespace PrintedPairedMotionRun
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
variable {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}

def chain (R : PrintedPairedMotionRun S P k) (s : Bool) : RawMatchingChain (printedDiagramSpec S) where
  matched n r i j := (R.packet n).stableVertex P S k r s i j
  mono := fun {_ _} h {_ _ _} hm =>
    TypedPairFinitePackets.stableVertex_mono _ _ (R.includes _ _ h) _ _ _ _ _ _ _ hm
  completion n := ⟨(R.packet n).installedReindex P S k s,fun r i j h=>h _ (fun _=>Finset.Subset.refl _)⟩
  sourceCovered := R.source s
  targetCovered := R.target s

def limitMotion (R : PrintedPairedMotionRun S P k) (s : Bool) : RawReindexing (printedDiagramSpec S) :=
  (R.chain s).finish

def readAt (R : PrintedPairedMotionRun S P k) (z : Bool→Diagram (printedDiagramSpec S))
    (n : ℕ) : P.ExactPairChart S k :=
  P.chartFromCompatible S k (fun s=>(R.packet n).installedReindex P S k s |>.map (z s))

theorem converges (R : PrintedPairedMotionRun S P k) (z : Bool→Diagram (printedDiagramSpec S)) :
    Tendsto (fun n s => ((R.packet n).installedReindex P S k s).map (z s)) atTop
      (𝓝 (fun s => (R.limitMotion s).map (z s))) :=
  tendsto_pi_nhds.mpr (fun s => (R.chain s).any_completions_tendsto
    (fun n=>(R.packet n).installedReindex P S k s)
    (fun n r i j h=>h _ (fun _=>Finset.Subset.refl _)) (z s))

theorem closedReadout (R : PrintedPairedMotionRun S P k) (gap : PrintedWidthTwo (L:=L) a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (U : ℕ→Set (P.ExactPairChart S k))
    (tested : ∀ n,∃ N K,IsClosed K ∧ K⊆U n ∧ ∀ m≥N,R.readAt z m∈K) :
    ∃ d : P.ExactPairChart S k,
      (∀ s,P.exactChartDiagram S k s d=(R.limitMotion s).map (z s)) ∧
      (∀ n,d∈U n) := by
  let d := P.chartFromCompatible S k (fun s=>(R.limitMotion s).map (z s))
  have ht := R.converges z
  have hP : P.PhysicalPairCompatible S k (fun s=>(R.limitMotion s).map (z s)) :=
    (P.physicalPairCompatible_isClosed S k).mem_of_tendsto ht (Eventually.of_forall
      fun n=>((R.packet n).installedMotion P S gap k).keeps_chart z hz)
  have hd : Tendsto (R.readAt z) atTop (𝓝 d) :=
    (P.chartFromCompatible_continuous S k).continuousAt.tendsto.comp ht
  refine ⟨d,P.chartFromCompatible_reads S k _ hP,?_⟩
  intro n
  obtain ⟨N,K,hK,hU,hN⟩ := tested n
  exact hU (hK.mem_of_tendsto hd (eventually_atTop.mpr ⟨N,hN⟩))

end PrintedPairedMotionRun
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedMotionRun.closedReadout

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

def PairWindowSpec.testsFromFiniteStage {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (U : Set (P.ExactPairChart S k)) (C : TypedPairFinitePackets a) : Prop :=
  ∃ K : Set (P.ExactPairChart S k), IsClosed K ∧ K⊆U ∧
    ∀ D : TypedPairFinitePackets a, D.Includes C →
      P.chartFromCompatible S k (fun s=>(D.installedReindex P S k s).map (z s))∈K

theorem PairWindowSpec.testsFromFiniteStage_mono {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (U : Set (P.ExactPairChart S k)) {B C : TypedPairFinitePackets a}
    (hBC : C.Includes B) (h : P.testsFromFiniteStage S k z U B) :
    P.testsFromFiniteStage S k z U C := by
  obtain ⟨K,hK,hU,hAll⟩ := h
  exact ⟨K,hK,hU,fun D h=>hAll D (TypedPairFinitePackets.includes_trans hBC h)⟩

structure PrintedCoveredPairedStage {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (U : Set (P.ExactPairChart S k))
    (d : PrintedRawPairSource (a:=a)) (B C : PrintedFiniteTypedPacket (a:=a)) : Prop where
  includes : C.1.Includes B.1
  source : ∃ j,C.1.stableVertex P S k d.rank d.side d.index j
  target : ∃ i,C.1.stableVertex P S k d.rank d.side i d.index
  tested : P.testsFromFiniteStage S k z U C.1

theorem PairWindowSpec.addCoverageToStage {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (U : Set (P.ExactPairChart S k))
    (d : PrintedRawPairSource (a:=a)) (B C : PrintedFiniteTypedPacket (a:=a))
    (hBC : C.1.Includes B.1) (hTest : P.testsFromFiniteStage S k z U C.1) :
    ∃ H : PrintedFiniteTypedPacket (a:=a), PrintedCoveredPairedStage P S k z U d B H := by
  obtain ⟨G,hGC,hGF,j,hj⟩ := C.1.coverSourceVertex C.2 P S k d.rank d.side d.index
  obtain ⟨H,hHG,hHF,i,hi⟩ := G.coverTargetVertex hGF P S k d.rank d.side d.index
  have hHC := TypedPairFinitePackets.includes_trans hGC hHG
  exact ⟨⟨H,hHF⟩,TypedPairFinitePackets.includes_trans hBC hHC,
    ⟨j,G.stableVertex_mono H hHG P S k _ _ _ _ hj⟩,⟨i,hi⟩,
    P.testsFromFiniteStage_mono S k z U hHC hTest⟩

def PrintedFiniteTypedPacket.iterate {a : Ordinal.{u}}
    (next : ℕ→PrintedFiniteTypedPacket (a:=a)→PrintedFiniteTypedPacket (a:=a))
    (B : PrintedFiniteTypedPacket (a:=a)) : ℕ→PrintedFiniteTypedPacket (a:=a) :=
  Nat.rec B next

theorem PrintedFiniteTypedPacket.iterate_includes {a : Ordinal.{u}}
    (next : ℕ→PrintedFiniteTypedPacket (a:=a)→PrintedFiniteTypedPacket (a:=a))
    (B : PrintedFiniteTypedPacket (a:=a)) (hNext : ∀ n C,(next n C).1.Includes C.1)
    {n m : ℕ} (h : n≤m) : (B.iterate next m).1.Includes (B.iterate next n).1 := by
  induction h with
  | refl => exact fun _=>Finset.Subset.refl _
  | @step m _ hi => exact TypedPairFinitePackets.includes_trans hi (hNext m (B.iterate next m))

set_option maxHeartbeats 1500000 in
theorem PairWindowSpec.motionRunFromTestSteps {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (U : ℕ→Set (P.ExactPairChart S k))
    (B₀ : PrintedFiniteTypedPacket (a:=a))
    (step : ∀ n (B : PrintedFiniteTypedPacket (a:=a)),
      ∃ C : PrintedFiniteTypedPacket (a:=a), C.1.Includes B.1 ∧ P.testsFromFiniteStage S k z (U n) C.1) :
    ∃ R : PrintedPairedMotionRun S P k,
      R.packet 0=B₀.1 ∧
        ∀ n,∃ N K,IsClosed K ∧ K⊆U n ∧ ∀ m≥N,R.readAt z m∈K := by
  let _ : Countable (Rank a) := hc
  let _ : Nonempty (PrintedRawPairSource (a:=a)) := ⟨⟨false,k,0⟩⟩
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (PrintedRawPairSource (a:=a))
  let M := PrintedFiniteTypedPacket (a:=a)
  have step' (n : ℕ) (B : M) : ∃ C : M, PrintedCoveredPairedStage P S k z (U n) (enum n) B C := by
    obtain ⟨C,hCB,hTest⟩ := step n B
    exact P.addCoverageToStage S k z (U n) (enum n) B C hCB hTest
  choose next hNext using step'
  let seq := B₀.iterate next
  have he (n : ℕ) : seq (n+1)=next n (seq n) := rfl
  have incl (n m : ℕ) (h : n≤m) : (seq m).1.Includes (seq n).1 :=
    B₀.iterate_includes next (fun n C=>(hNext n C).includes) h
  let R : PrintedPairedMotionRun S P k := by
    refine ⟨fun n=>(seq n).1,incl,?_,?_⟩
    · intro s r i
      obtain ⟨n,hn⟩ := hEnum (⟨s,r,i⟩ : PrintedRawPairSource)
      have h := (hNext n (seq n)).source
      rw [hn,←he n] at h
      exact ⟨n+1,h⟩
    · intro s r j
      obtain ⟨n,hn⟩ := hEnum (⟨s,r,j⟩ : PrintedRawPairSource)
      have h := (hNext n (seq n)).target
      rw [hn,←he n] at h
      exact ⟨n+1,h⟩
  refine ⟨R,rfl,?_⟩
  intro n
  obtain ⟨K,hK,hU,hAll⟩ := (hNext n (seq n)).tested
  refine ⟨n+1,K,hK,hU,?_⟩
  intro m hm
  apply hAll (seq m).1
  rw [←he n]
  exact incl _ _ hm

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.motionRunFromTestSteps


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def Shape.EntryAgreeAt {a : Ordinal.{u}} {r : Rank a} (sh : Shape r) :
    sh.Entry→sh.Entry→ℕ→Prop :=
  match sh with
  | .base _ => fun u v j=>u j=v j
  | .successor _ _ _ => fun u v j=>u j=v j
  | .limit _ _ _ => fun u v j=>u j=v j

theorem Shape.entryAgreeAt_refl {a : Ordinal.{u}} {r : Rank a} (sh : Shape r)
    (x : sh.Entry) (j : ℕ) : sh.EntryAgreeAt x x j := by cases sh <;> rfl

theorem Shape.entryFiniteRefine {a : Ordinal.{u}} {r : Rank a} (sh : Shape r)
    (x : sh.Entry) {U : Set sh.Entry} (hU : IsOpen U) (hx : x∈U) :
    ∃ J : Finset ℕ, ∀ y : sh.Entry, (∀ j∈J,sh.EntryAgreeAt x y j) → y∈U := by
  have h {B : Type} [TopologicalSpace B] (x : ℕ→B) (U : Set (ℕ→B))
      (hU : IsOpen U) (hx : x∈U) :
      ∃ J : Finset ℕ, ∀ y : ℕ→B, (∀ j∈J,x j=y j) → y∈U := by
    obtain ⟨J,V,hV,hTail⟩ := isOpen_pi_iff.mp hU x hx
    exact ⟨J,fun y hy=>hTail (fun j hj=>hy j hj ▸ (hV j hj).2)⟩
  cases sh
  · exact h x U hU hx
  · exact h x U hU hx
  · exact h x U hU hx

/-- A genuine finitely supported basic cylinder; its single center
keeps the actual slot and digit values typed without casts. -/
structure PrintedRawFiniteCylinder {a : Ordinal.{u}} (D : DiagramSpec a) where
  center : Diagram D
  ranks : Finset (Rank a)
  rows : Rank a→Finset ℕ
  digits : Rank a→ℕ→Finset ℕ

def PrintedRawFiniteCylinder.read {a : Ordinal.{u}} {D : DiagramSpec a}
    (B : PrintedRawFiniteCylinder D) : Set (Diagram D) :=
  {z | ∀ r∈B.ranks, ∀ i∈B.rows r, ∀ d∈B.digits r i, (D.shape r).EntryAgreeAt (B.center r i) (z r i) d}

theorem PrintedRawFiniteCylinder.contains_center {a : Ordinal.{u}} {D : DiagramSpec a}
    (B : PrintedRawFiniteCylinder D) : B.center∈B.read :=
  fun r _ _i _ d _=>(D.shape r).entryAgreeAt_refl _ d

theorem Shape.isClopen_entryAgreeAt {a : Ordinal.{u}} {r : Rank a}
    (sh : Shape r) (x : sh.Entry) (j : ℕ) : IsClopen {z : sh.Entry | sh.EntryAgreeAt x z j} := by
  cases sh <;>
    · let S := (fun z : ℕ→_=>z j) ⁻¹' ({x j} : Set _)
      have hS : IsClopen S := (isClopen_discrete _).preimage (continuous_apply j)
      convert hS using 1
      ext z
      exact eq_comm

theorem PrintedRawFiniteCylinder.clopen {a : Ordinal.{u}} {D : DiagramSpec a}
    (B : PrintedRawFiniteCylinder D) : IsClopen B.read := by
  let S := B.ranks
  let R := B.rows
  let J := B.digits
  have he : B.read = ⋂ r : ↥S, ⋂ i : ↥(R r.1), ⋂ j : ↥(J r.1 i.1),
      (fun z : Diagram D=>z r.1 i.1) ⁻¹' {w | (D.shape r.1).EntryAgreeAt (B.center r.1 i.1) w j.1} := by
    ext z
    simp only [PrintedRawFiniteCylinder.read,mem_ofPred_eq,mem_iInter,mem_preimage]
    exact ⟨fun g r i j => g r.1 r.2 i.1 i.2 j.1 j.2,
      fun g r hr i hi j hj => g ⟨r,hr⟩ ⟨i,hi⟩ ⟨j,hj⟩⟩
  rw [he]
  apply isClopen_iInter_of_finite
  intro r
  apply isClopen_iInter_of_finite
  intro i
  apply isClopen_iInter_of_finite
  intro j
  exact ((D.shape r.1).isClopen_entryAgreeAt (B.center r.1 i.1) j.1).preimage
    ((continuous_apply i.1).comp (continuous_apply r.1))

theorem printedRawFiniteCylinder_refine {a : Ordinal.{u}} {D : DiagramSpec a}
    (x : Diagram D) {U : Set (Diagram D)} (hU : IsOpen U) (hx : x∈U) :
    ∃ B : PrintedRawFiniteCylinder D,B.center=x ∧ B.read⊆U := by
  obtain ⟨F,V,hV,hClose⟩ := isOpen_pi_iff.mp hU x hx
  have hRows (r : Rank a) : ∃ R : Finset ℕ, ∃ W : ℕ→Set ((D.shape r).Entry),
      (∀ i∈R,IsOpen (W i) ∧ x r i∈W i) ∧ ((↑R : Set ℕ).pi W ⊆ V r ∨ r∉F) := by
    by_cases hr : r∈F
    · obtain ⟨R,W,hOpenRW,hSubs⟩ := isOpen_pi_iff.mp (hV r hr).1 (x r) (hV r hr).2
      exact ⟨R,W,hOpenRW,Or.inl hSubs⟩
    · exact ⟨∅,fun _=>univ,by simp,Or.inr hr⟩
  choose R W hRW hR using hRows
  have hDigits (r : Rank a) (i : ℕ) :
      ∃ J : Finset ℕ, ∀ z : (D.shape r).Entry,
       (∀ d∈J,(D.shape r).EntryAgreeAt (x r i) z d) → i∈R r → z∈W r i := by
    by_cases hi : i∈R r
    · obtain ⟨J,hJ⟩ := (D.shape r).entryFiniteRefine (x r i) (hRW r i hi).1 (hRW r i hi).2
      exact ⟨J,fun z hz _=>hJ z hz⟩
    · exact ⟨∅,fun _ _ hi'=>False.elim (hi hi')⟩
  choose J hJ using hDigits
  refine ⟨⟨x,F,R,J⟩,rfl,?_⟩
  intro y hy
  apply hClose
  intro r hr
  have hr : r∈F := hr
  apply (hR r).resolve_right (fun h=>h hr)
  exact fun i hi=>hJ r i (y r i) (hy r hr i hi) hi

theorem printedRawPairFiniteCylinder_refine {a : Ordinal.{u}} {D : DiagramSpec a}
    (x : Bool→Diagram D) {U : Set (Bool→Diagram D)} (hU : IsOpen U) (hx : x∈U) :
    ∃ B : Bool→PrintedRawFiniteCylinder D, (∀ s,(B s).center=x s) ∧
      {z | ∀ s,z s∈(B s).read}⊆U := by
  obtain ⟨F,V,hV,hClose⟩ := isOpen_pi_iff.mp hU x hx
  have hSide (s : Bool) : ∃ B : PrintedRawFiniteCylinder D, B.center=x s ∧ (B.read⊆V s ∨ s∉F) := by
    by_cases hs : s∈F
    · obtain ⟨B,hB,hL⟩ := printedRawFiniteCylinder_refine (x s) (hV s hs).1 (hV s hs).2
      exact ⟨B,hB,Or.inl hL⟩
    · exact ⟨⟨x s,∅,fun _=>∅,fun _ _=>∅⟩,rfl,Or.inr hs⟩
  choose B hB hL using hSide
  refine ⟨B,hB,fun z hz=>hClose (fun s hs=>((hL s).resolve_right (fun h=>h hs)) (hz s))⟩

theorem PairWindowSpec.chart_finite_read_refinement {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (d : P.ExactPairChart S k) (U : Set (P.ExactPairChart S k)) (hU : IsOpen U) (hd : d∈U) :
    ∃ B : Bool→PrintedRawFiniteCylinder (printedDiagramSpec S),
      (∀ s,(B s).center=P.exactChartDiagram S k s d) ∧
      ∀ c, (∀ s,P.exactChartDiagram S k s c∈(B s).read) → c∈U := by
  let E := P.chartRawHomeomorph S k
  have hOpen : IsOpen (E '' U) := E.isOpenMap U hU
  obtain ⟨V,hV,hE⟩ := isOpen_induced_iff.mp hOpen
  have hPoint : (E d).1∈V := by
    change E d∈Subtype.val ⁻¹' V
    rw [hE]
    exact mem_image_of_mem E hd
  obtain ⟨B,hB,hRef⟩ := printedRawPairFiniteCylinder_refine (E d).1 hV hPoint
  refine ⟨B,hB,?_⟩
  intro c hc
  have he : E c∈Subtype.val ⁻¹' V := hRef hc
  rw [hE] at he
  obtain ⟨b,hb,e⟩ := he
  exact E.injective e ▸ hb

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.chart_finite_read_refinement

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedScheduleLadder_index_injective {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (r : Rank a) (hr : IsSuccLimit r.1) :
    Injective (fun n => (scheduleLadder L r hr n).1.1) :=
  fun _i _j he => (L.increasing r.1 hr).injective (Subtype.ext he)

theorem printedScheduleLadder_eventually_avoids {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (r : Rank a) (hr : IsSuccLimit r.1) (F : Set Ordinal.{u}) (hF : F.Finite) :
    ∀ᶠ n : ℕ in atTop, (scheduleLadder L r hr n).1.1∉F := by
  let h := fun n => (scheduleLadder L r hr n).1.1
  have hFinite : (h ⁻¹' F).Finite := hF.preimage (printedScheduleLadder_index_injective r hr).injOn
  obtain ⟨N,hN⟩ := hFinite.bddAbove
  exact eventually_atTop.mpr ⟨N+1,fun n hn he=>
    (not_le_of_gt (Nat.lt_add_one N)) (hn.trans (hN he))⟩

theorem printedScheduleLadder_eventually_past {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (r : Rank a) (hr : IsSuccLimit r.1) (h : Countable (Rank a))
    {k : Ordinal.{u}} (hk : k<r.1) :
    ∀ᶠ n : ℕ in atTop, k < (scheduleLadder L r hr n).1.1 := by
  let _ : Countable (Rank a) := h
  let f : Iio r.1→Rank a := fun q=>⟨q.1,
    (show q.1<r.1 from q.2).trans (show r.1<a from r.2)⟩
  have ct : Countable (Iio r.1) := Function.Injective.countable (f:=f)
    (fun _ _ e=>Subtype.ext (congrArg (fun q : Rank a=>q.1) e))
  obtain ⟨N,hN⟩ := L.cofinal r.1 hr ct k hk
  refine eventually_atTop.mpr ⟨N+1,fun n hn=>hN.trans_lt ?_⟩
  exact L.increasing r.1 hr (Nat.lt_of_succ_le hn)

theorem printedPaths_eventually_prefix_distinct
    (encode : ∀ n, (Fin (n+1)→ℕ) ≃ ℕ) {x y : ℕ→ℕ} (h : x≠y) :
    ∀ᶠ n in atTop,prefixRead n (encode n) x≠prefixRead n (encode n) y := by
  obtain ⟨j,hj⟩ : ∃ j,x j≠y j := by
    by_contra H
    exact h (funext (fun i=>by by_contra e;exact H ⟨i,e⟩))
  refine eventually_atTop.mpr ⟨j,fun n hn he=>hj ?_⟩
  exact congrFun ((encode n).injective he) ⟨j,Nat.lt_succ_of_le hn⟩

/-- One depth works for the whole finite bank of old physical paths.
Banned ranks may include all retained ranks and their two neighbors.
Below each crossed limit, a specified cut is passed; within each
same-tree comparison, old distinct branches have split by that depth. -/
theorem printedOldPath_choose_uniform_depth {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    {I : Type v} [Finite I] (r : I→Rank a) (hr : ∀ i,IsSuccLimit (r i).1)
    (path : I→ℕ→ℕ) (bans : Set Ordinal.{u}) (hB : bans.Finite)
    (stop : (i : I)→Option (Before (r i)))
    (compare : I→I→Prop)
    (hCompare : ∀ i j, compare i j→ path i≠path j) :
    ∃ N : ℕ, ∀ n≥N,
      (∀ i, (scheduleLadder L (r i) (hr i) n).1.1∉bans) ∧
      (∀ i z, stop i=some z→ z.1.1 < (scheduleLadder L (r i) (hr i) n).1.1) ∧
      (∀ i j, compare i j→ prefixRead n (S.words (r i) n) (path i) ≠
        prefixRead n (S.words (r i) n) (path j)) := by
  apply eventually_atTop.mp
  have A : ∀ᶠ n : ℕ in atTop, ∀ i, (scheduleLadder L (r i) (hr i) n).1.1∉bans :=
    Filter.eventually_all.mpr (fun i=>printedScheduleLadder_eventually_avoids (r i) (hr i) bans hB)
  have B : ∀ᶠ n : ℕ in atTop, ∀ i z, stop i=some z→z.1.1<(scheduleLadder L (r i) (hr i) n).1.1 := by
    apply Filter.eventually_all.mpr
    intro i
    cases he : stop i with
    | none => exact Filter.Eventually.of_forall (fun _ _ hh=>nomatch hh)
    | some z =>
      have hEv := printedScheduleLadder_eventually_past (L:=L) (r i) (hr i) hc z.2
      exact hEv.mono (fun n hn b hb=> (Option.some.inj hb) ▸ hn)
  have C : ∀ᶠ n : ℕ in atTop, ∀ i j, compare i j→
      prefixRead n (S.words (r i) n) (path i)≠prefixRead n (S.words (r i) n) (path j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hh : compare i j
    · exact (printedPaths_eventually_prefix_distinct (S.words (r i)) (hCompare i j hh)).mono (fun _ hn _=>hn)
    · exact Filter.Eventually.of_forall (fun _ h=>False.elim (hh h))
  exact A.and (B.and C)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOldPath_choose_uniform_depth

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printed_entryAgreeAt_of_cast {a : Ordinal.{u}} {r : Rank a} {sh t : Shape r}
    (e : sh=t) (x y : sh.Entry) (j : ℕ) :
    t.EntryAgreeAt (Eq.mp (congrArg Shape.Entry e) x) (Eq.mp (congrArg Shape.Entry e) y) j →
      sh.EntryAgreeAt x y j := by subst t; exact id

/-- Use the actual printed position codes. A test of digit j on a
limit branch is strengthened to its actual finite rung prefix. -/
def printedRawCenteredCheck {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (z : Diagram (printedDiagramSpec S)) (r : Rank a) (i j : ℕ) : PrintedRawFiniteRead L S :=
  match e : (printedDiagramSpec S).shape r with
  | .base hr => .base r hr 0 i j ((Eq.mp (congrArg Shape.Entry e) (z r i) : ℕ→Bool) j)
  | .successor q hr _ => .bit q.1 r hr 0 i 0 j ((Eq.mp (congrArg Shape.Entry e) (z r i) : ℕ→Bool) j)
  | .limit hr _ _ => .path r hr 0 i j 0 (prefixRead j (S.words r j)
      (Eq.mp (congrArg Shape.Entry e) (z r i)))

theorem printedRawCenteredCheck_target_iff_read {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (z : Diagram (printedDiagramSpec S)) (r : Rank a) (i j : ℕ) :
    (printedRawCenteredCheck S z r i j).targetHolds z ∧
    ∀ w : Diagram (printedDiagramSpec S),(printedRawCenteredCheck S z r i j).targetHolds w →
      ((printedDiagramSpec S).shape r).EntryAgreeAt (z r i) (w r i) j := by
  let P : PairWindowSpec := printedRawReaderSpec
  unfold printedRawCenteredCheck
  split
  · rename_i hr e
    constructor
    · change occurrenceReadRaw P S r (fun _=>z) (.base false r hr i) j=_
      rw [occurrenceReadRaw_base P S r _ false r hr i e]
    · intro w hw
      change occurrenceReadRaw P S r (fun _=>w) (.base false r hr i) j=_ at hw
      rw [occurrenceReadRaw_base P S r _ false r hr i e] at hw
      exact printed_entryAgreeAt_of_cast e _ _ j hw.symm
  · rename_i q hr p e
    constructor
    · change occurrenceReadRaw P S r (fun _=>z) (.bit false q.1 r hr i j)=_
      rw [occurrenceReadRaw_bit P S r _ false r q hr i j p e]
    · intro w hw
      change occurrenceReadRaw P S r (fun _=>w) (.bit false q.1 r hr i j)=_ at hw
      rw [occurrenceReadRaw_bit P S r _ false r q hr i j p e] at hw
      exact printed_entryAgreeAt_of_cast e _ _ j hw.symm
  · rename_i hr ladder code e
    constructor
    · change prefixRead j (S.words r j) (occurrenceReadRaw P S r (fun _=>z) (.path false r hr i))=_
      rw [occurrenceReadRaw_path P S r _ false r hr i ladder code e]
    · intro w hw
      change prefixRead j (S.words r j) (occurrenceReadRaw P S r (fun _=>w) (.path false r hr i))=_ at hw
      rw [occurrenceReadRaw_path P S r _ false r hr i ladder code e] at hw
      apply printed_entryAgreeAt_of_cast e _ _ j
      exact (congrFun ((S.words r j).injective hw) ⟨j,Nat.lt_succ_self _⟩).symm

def PrintedRawFiniteCylinder.targetTests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (B : PrintedRawFiniteCylinder (printedDiagramSpec S)) :
    List (PrintedRawFiniteRead L S) :=
  B.ranks.toList.flatMap (fun r=> (B.rows r).toList.flatMap (fun i=>
    (B.digits r i).toList.map (printedRawCenteredCheck S B.center r i)))

theorem PrintedRawFiniteCylinder.targetTests_at_center {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (B : PrintedRawFiniteCylinder (printedDiagramSpec S)) :
    ∀ q∈B.targetTests S,q.targetHolds B.center := by
  intro q hq
  obtain ⟨r,_,hR⟩ := List.mem_flatMap.mp hq
  obtain ⟨i,_,hI⟩ := List.mem_flatMap.mp hR
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hI
  exact (printedRawCenteredCheck_target_iff_read S B.center r i j).1

theorem PrintedRawFiniteCylinder.targetTests_into_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (hx : ∀ q∈B.targetTests S,q.targetHolds x) : x∈B.read := by
  intro r hr i hi d hd
  exact (printedRawCenteredCheck_target_iff_read S B.center r i d).2 x
    (hx _ (List.mem_flatMap.mpr ⟨r,Finset.mem_toList.mpr hr,
        List.mem_flatMap.mpr ⟨i,Finset.mem_toList.mpr hi,
          List.mem_map_of_mem (Finset.mem_toList.mpr hd)⟩⟩))

theorem PairWindowSpec.chart_finite_target_tests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (d : P.ExactPairChart S k) (U : Set (P.ExactPairChart S k)) (hU : IsOpen U) (hd : d∈U) :
    ∃ W : Bool→List (PrintedRawFiniteRead L S),
      (∀ s q, q∈W s → q.targetHolds (P.exactChartDiagram S k s d)) ∧
      ∀ c, (∀ s q, q∈W s → q.targetHolds (P.exactChartDiagram S k s c)) → c∈U := by
  obtain ⟨B,hB,hR⟩ := P.chart_finite_read_refinement S k d U hU hd
  refine ⟨fun s=>(B s).targetTests S,?_,?_⟩
  · intro s q hq
    rw [←hB s]
    exact (B s).targetTests_at_center S q hq
  · intro c hc
    exact hR c (fun s=>(B s).targetTests_into_read S _ (hc s))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.chart_finite_target_tests

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedOrdinalSucc_injective : Injective (fun q : Ordinal.{u}=>q+1) := by
  intro x y he
  change x+1=y+1 at he
  rcases lt_trichotomy x y with hg|he'|hl
  · have z : x+1≤y := by
      change Order.succ x≤y
      exact Order.succ_le_iff.mpr hg
    rw [he] at z
    exact False.elim ((not_le_of_gt (lt_add_one y)) z)
  · exact he'
  · have z : y+1≤x := by
      change Order.succ y≤x
      exact Order.succ_le_iff.mpr hl
    rw [←he] at z
    exact False.elim ((not_le_of_gt (lt_add_one x)) z)

def printedOldPath_bannedRanks (F : Set Ordinal.{u}) (k : Ordinal.{u}) : Set Ordinal.{u} :=
  F ∪ (fun q=>q+1) '' F ∪ (fun q=>q+1) ⁻¹' F ∪ ({k,k+1,k+2} : Set Ordinal.{u})

theorem printedOldPath_bannedRanks_finite (F : Set Ordinal.{u}) (hF : F.Finite) (k : Ordinal.{u}) :
    (printedOldPath_bannedRanks F k).Finite :=
  ((hF.union (hF.image _)).union (hF.preimage printedOrdinalSucc_injective.injOn)).union (by simp)

theorem printedOldPath_bannedRanks_notMem (F : Set Ordinal.{u}) (k r : Ordinal.{u})
    (h : r∉printedOldPath_bannedRanks F k) :
    r≠k ∧ r≠k+1 ∧ r≠k+2 ∧ ∀ q∈F,r≠q ∧ r≠q+1 ∧ r+1≠q := by
  have hWin : r∉({k,k+1,k+2} : Set Ordinal.{u}) :=
    fun e=>h (Or.inr e)
  have hWin' : r≠k ∧ r≠k+1 ∧ r≠k+2 := by simpa using hWin
  refine ⟨hWin'.1,hWin'.2.1,hWin'.2.2,fun q hq=>?_⟩
  exact ⟨fun e=>h (Or.inl (Or.inl (Or.inl (e.symm ▸ hq)))),
    fun e=>h (Or.inl (Or.inl (Or.inr ⟨q,hq,e.symm⟩))),
    fun e=>h (Or.inl (Or.inr (show r+1∈F by rw [e]; exact hq)))⟩

theorem printedAddressRungs_no_adjacent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (gap : PrintedWidthTwo (L:=L) a) (r s : Rank a)
    (hr : IsSuccLimit r.1) (hs : IsSuccLimit s.1) (n m : ℕ) :
    ¬ (scheduleLadder L r hr n).1.1+1=(scheduleLadder L s hs m).1.1 := by
  intro hn
  have hL : (scheduleLadder L r hr n).1.1 < (scheduleLadder L s hs m).1.1 := by
    rw [←hn]
    exact lt_add_one _
  have g := gap (scheduleLadder L r hr n).1 (scheduleLadder L s hs m).1 ⟨⟨r,hr,n,rfl⟩⟩
    ⟨⟨s,hs,m,rfl⟩⟩ hL
  rw [←hn,←one_add_one_eq_two,←add_assoc] at g
  exact (not_lt_of_ge (lt_add_one _).le) g

/-- The path-freezing geometry before new vertices are installed:
after one finite depth the old continuations cannot be incident with
old fixed ranks, the split window, or one another. The additional
cut for a tree crossing the split keeps each new rung on its own side. -/
theorem printedOldPath_freeze_geometry {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (gap : PrintedWidthTwo (L:=L) a)
    {I : Type v} [Finite I] (r : I→Rank a) (hr : ∀ i,IsSuccLimit (r i).1)
    (path : I→ℕ→ℕ) (old : Set Ordinal.{u}) (hOld : old.Finite) (k : Rank a)
    (compare : I→I→Prop) (hCompare : ∀ i j,compare i j→path i≠path j) :
    let node := fun i n => (scheduleLadder L (r i) (hr i) n).1.1
    ∃ N, ∀ n≥N,
      (∀ i, node i n≠k.1 ∧ node i n≠k.1+1 ∧ node i n≠k.1+2) ∧
      (∀ i q, q∈old → node i n≠q ∧ node i n≠q+1 ∧ node i n+1≠q) ∧
      (∀ i, k.1<(r i).1 → k.1+2<node i n) ∧
      (∀ i j, compare i j→ prefixRead n (S.words (r i) n) (path i)≠
        prefixRead n (S.words (r i) n) (path j)) ∧
      (∀ i m j, node i n+1≠node j m) := by
  let stop : (i : I)→Option (Before (r i)) := fun i =>
    if h : k.1<(r i).1 then
      some ⟨⟨k.1+2,by
        have hr' : k.1+2<(r i).1 := by
          rw [←one_add_one_eq_two,←add_assoc]
          exact (hr i).succ_lt ((hr i).succ_lt h)
        exact hr'.trans (show (r i).1<a from (r i).2)⟩, by
        change k.1+2<(r i).1
        rw [←one_add_one_eq_two,←add_assoc]
        exact (hr i).succ_lt ((hr i).succ_lt h)⟩
      else none
  obtain ⟨N,hN⟩ := printedOldPath_choose_uniform_depth S hc r hr path (printedOldPath_bannedRanks old k.1)
    (printedOldPath_bannedRanks_finite old hOld k.1) stop compare hCompare
  refine ⟨N,fun n hn=>?_⟩
  obtain ⟨hR,hK,hComp⟩ := hN n hn
  have hF (i : I) := printedOldPath_bannedRanks_notMem old k.1 _ (hR i)
  refine ⟨fun i=>⟨(hF i).1,(hF i).2.1,(hF i).2.2.1⟩,
    fun i q hq=>(hF i).2.2.2 q hq,?_,hComp,fun i m j=>?_⟩
  · intro i hi
    have H := hK i
    unfold stop at H
    rw [dite_eq_left hi] at H
    exact H _ rfl
  · exact printedAddressRungs_no_adjacent gap (r i) (r j) (hr i) (hr j) n m

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOldPath_freeze_geometry

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

namespace PrintedRawFiniteRead
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def targetAsSource : PrintedRawFiniteRead L S→PrintedRawFiniteRead L S
  | .base r h _ j n b => .base r h j j n b
  | .bit q r h _ j _ m b => .bit q r h j j m m b
  | .path r h _ j n _ m => .path r h j j n m m

theorem targetAsSource_reads (Q : PrintedRawFiniteRead L S) (x : Diagram (printedDiagramSpec S)) :
    Q.targetAsSource.sourceHolds x ↔ Q.targetHolds x := by cases Q <;> rfl

theorem targetHolds_isClopen (Q : PrintedRawFiniteRead L S) :
    IsClopen {x | Q.targetHolds x} := by
  have he : {x | Q.targetAsSource.sourceHolds x}={x | Q.targetHolds x} :=
    Set.ext (fun x=>Q.targetAsSource_reads x)
  rw [←he]
  exact Q.targetAsSource.sourceHolds_isClopen

end PrintedRawFiniteRead

/-- A closed stage certificate can be discharged by the literal raw
tests extracted from a finite chart cylinder, once their actual
source slots have been placed. Bit, payload and entire finite
path-prefix readings are preserved by all later completions. -/
theorem PairWindowSpec.certifyFromRawTests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (C : TypedPairFinitePackets a) (U : Set (P.ExactPairChart S k))
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hs : ∀ s q, q∈W s → q.sourceHolds (z s))
    (hm : ∀ s q, q∈W s → q.respectsMatch
      (fun r i j=>C.stableVertex P S k r s i j))
    (hU : ∀ d, (∀ s q, q∈W s → q.targetHolds (P.exactChartDiagram S k s d))→d∈U) :
    P.testsFromFiniteStage S k z U C := by
  let K : Set (P.ExactPairChart S k) :=
    ⋂ s, ⋂ q : PrintedRawFiniteRead L S, ⋂ (_ : q∈W s),
      (P.exactChartDiagram S k s) ⁻¹' {x | q.targetHolds x}
  have hK : IsClosed K := by
    unfold K
    exact isClosed_iInter fun s=>isClosed_iInter fun q=>isClosed_iInter fun _=>
      q.targetHolds_isClopen.1.preimage (P.exactChartDiagram_continuous S k s)
  refine ⟨K,hK,?_,?_⟩
  · intro d hd
    apply hU d
    simpa only [K,mem_iInter,mem_preimage,mem_ofPred_eq] using hd
  · intro D hDC
    let F := D.installedReindex P S k
    have hd : P.PhysicalPairCompatible S k (fun s=>(F s).map (z s)) :=
      (D.installedMotion P S gap k).keeps_chart z hz
    simp only [K,mem_iInter,mem_preimage,mem_ofPred_eq]
    intro s q hq
    rw [P.chartFromCompatible_reads S k _ hd]
    exact q.forces_target (z s) _ (hm s q hq) (hs s q hq) (F s)
      (fun _ _ _ h=>h D hDC)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.certifyFromRawTests

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace PrintedRawFiniteRead
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def targetSlots : PrintedRawFiniteRead L S→List (Rank a×ℕ)
  | .base r _ _ j _ _ => [(r,j)]
  | .bit q r _ _ j _ m _ => [(r,j),(q,m)]
  | .path r h _ j n _ m => [(r,j),((scheduleLadder L r h n).1,m)]

def reassignSource (pick : Rank a→ℕ→ℕ) : PrintedRawFiniteRead L S→PrintedRawFiniteRead L S
  | .base r h _ j n b => .base r h (pick r j) j n b
  | .bit q r h _ j _ m b => .bit q r h (pick r j) j (pick q m) m b
  | .path r h _ j n _ m => .path r h (pick r j) j n (pick (scheduleLadder L r h n).1 m) m

theorem reassignSource_targetHolds (R : PrintedRawFiniteRead L S) (pick : Rank a→ℕ→ℕ)
    (x : Diagram (printedDiagramSpec S)) :
    (R.reassignSource pick).targetHolds x ↔ R.targetHolds x := by
  cases R <;> rfl

theorem reassignSource_respectsMatch (R : PrintedRawFiniteRead L S) (pick : Rank a→ℕ→ℕ)
    (G : Rank a→ℕ→ℕ→Prop) :
    (R.reassignSource pick).respectsMatch G ↔ ∀ t∈R.targetSlots,G t.1 (pick t.1 t.2) t.2 := by
  cases R <;> simp [reassignSource,respectsMatch,targetSlots]

end PrintedRawFiniteRead

/-- The local request compiler for one actual open chart. Once
the requested target slots are placed and their selected raw
observations are witnessed in the physical source, all future
whole completions lie in the tested chart. A limit request places
its rung prefix node separately from its limit roster vertex. -/
theorem PairWindowSpec.certifyFromPlacedChartRequests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (C : TypedPairFinitePackets a) (U : Set (P.ExactPairChart S k))
    (W : Bool→List (PrintedRawFiniteRead L S)) (pick : Bool→Rank a→ℕ→ℕ)
    (hU : ∀ d, (∀ s q, q∈W s → q.targetHolds (P.exactChartDiagram S k s d))→d∈U)
    (hMatches : ∀ s q, q∈W s → ∀ t∈q.targetSlots,C.stableVertex P S k t.1 s (pick s t.1 t.2) t.2)
    (scores : ∀ s q, q∈W s → (q.reassignSource (pick s)).sourceHolds (z s)) :
    P.testsFromFiniteStage S k z U C := by
  let W' := fun s=>(W s).map (PrintedRawFiniteRead.reassignSource (pick s))
  apply P.certifyFromRawTests S gap k z hz C U W'
  · intro s q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact scores s r hr
  · intro s q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact (r.reassignSource_respectsMatch _ _).mpr (hMatches s r hr)
  · intro d h
    apply hU d
    intro s r hr
    apply (r.reassignSource_targetHolds (pick s) _).mp
    exact h s _ (List.mem_map_of_mem hr)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.certifyFromPlacedChartRequests

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- A class alone already controls the shared bit. No member graph
or representative equality at the target is required. -/
theorem TypedPairFinitePackets.firstClassTarget {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (s t : Bool) (i j : ℕ)
    (hP : pairRawParentKey P S k r s ((B.installedReindex P S k s).perm r i) =
      pairRawParentKey P S k r t j)
    (hK : (P.firstClassKey S k r hr s i).2.1=(P.firstClassKey S k r hr t j).2.1)
    (hClass : ((P.firstClassKey S k r hr s i).2.2,(P.firstClassKey S k r hr t j).2.2)∈
      (B.firstClasses (pairRawParentKey P S k r s i) (P.firstClassKey S k r hr s i).2.1).graph) :
    P.firstClassKey S k r hr s ((B.installedReindex P S k s).perm r i) =
      P.firstClassKey S k r hr t j := by
  unfold PairWindowSpec.firstClassKey
  apply Prod.ext hP
  rw [B.first_read,typedClassChildPermutation_tracks_class]
  exact Prod.ext hK ((B.firstClasses _ _).perm_matches hClass)

theorem TypedPairFinitePackets.extraClassTarget {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+2) (s : Bool) (hS : P.extra s=true) (i j : ℕ)
    (hP : pairRawParentKey P S k r s ((B.installedReindex P S k s).perm r i) =
      pairRawParentKey P S k r s j)
    (hClass : ((P.extraClassKey S k r hr s hS i).2,(P.extraClassKey S k r hr s hS j).2)∈
      (B.extraClasses s (pairRawParentKey P S k r s i)).graph) :
    P.extraClassKey S k r hr s hS ((B.installedReindex P S k s).perm r i) =
      P.extraClassKey S k r hr s hS j := by
  unfold PairWindowSpec.extraClassKey
  apply Prod.ext hP
  rw [B.extra_read]
  exact (B.extraClasses s _).perm_matches hClass

theorem PairWindowSpec.readBit_movetoImage {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k q r : Rank a)
    (h : q.1+1=r.1) (F : Bool→RawReindexing (printedDiagramSpec S))
    (z : Bool→Diagram (printedDiagramSpec S)) (s : Bool) (i l : ℕ) :
    occurrenceReadRaw P S k (fun s => (F s).map (z s)) (.bit s q r h ((F s).perm r i) ((F s).perm q l)) =
      occurrenceReadRaw P S k z (.bit s q r h i l) := by
  obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
  rw [occurrenceReadRaw_bit P S k _ s r ⟨q,hq⟩ h _ _ p e,
      occurrenceReadRaw_bit P S k _ s r ⟨q,hq⟩ h _ _ p e,(F s).cast_map_entry r _ e]
  change (Eq.mp (congrArg Shape.Entry e) (z s r i) : ℕ→Bool) (((F s).perm q).symm ((F s).perm q l)) =
    (Eq.mp (congrArg Shape.Entry e) (z s r i) : ℕ→Bool) l
  rw [Equiv.symm_apply_apply]

theorem PairWindowSpec.bitDemand_of_movedOwner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k q r : Rank a)
    (h : q.1+1=r.1) (F : Bool→RawReindexing (printedDiagramSpec S))
    (z : Bool→Diagram (printedDiagramSpec S))
    (hP : P.PhysicalPairCompatible S k (fun s => (F s).map (z s)))
    (s t : Bool) (i l j m : ℕ)
    (hOwner : P.bitOwner S k q r (printedPairEdgeMode k q r h) s ((F s).perm r i) ((F s).perm q l) =
      P.bitOwner S k q r (printedPairEdgeMode k q r h) t j m) :
    occurrenceReadRaw P S k (fun s => (F s).map (z s)) (.bit t q r h j m) =
      occurrenceReadRaw P S k z (.bit s q r h i l) := by
  let X := PrintedPairOccurrence.bit s q r h ((F s).perm r i) ((F s).perm q l)
  let Y := PrintedPairOccurrence.bit t q r h j m
  have hO : P.occurrenceOwner S k X=P.occurrenceOwner S k Y := by
    exact congrArg (PrintedPairOwner.bit r) hOwner
  have hh := hP X Y hO
  have hF : congrArg PrintedPairOwner.Fibre hO = (rfl : Bool=Bool) := Subsingleton.elim _ _
  have hCast : Eq.mp (congrArg PrintedPairOwner.Fibre hO)
      (occurrenceReadRaw P S k (fun s => (F s).map (z s)) X) =
      occurrenceReadRaw P S k (fun s => (F s).map (z s)) X :=
    congrArg (fun e : Bool=Bool=>Eq.mp e (occurrenceReadRaw P S k (fun s => (F s).map (z s)) X)) hF
  exact hh.symm.trans (hCast.trans (P.readBit_movetoImage S k q r h F z s i l))


theorem TypedPairFinitePackets.firstClassCommonBit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (hr : k.1+1=r.1)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (s t : Bool) (i l j m : ℕ)
    (hP : pairRawParentKey P S k r s ((B.installedReindex P S k s).perm r i) =
      pairRawParentKey P S k r t j)
    (hK : (P.firstClassKey S k r hr.symm s i).2.1=(P.firstClassKey S k r hr.symm t j).2.1)
    (hClass : ((P.firstClassKey S k r hr.symm s i).2.2,(P.firstClassKey S k r hr.symm t j).2.2)∈
      (B.firstClasses (pairRawParentKey P S k r s i) (P.firstClassKey S k r hr.symm s i).2.1).graph)
    (hL : P.vertexOwner S k k s ((B.installedReindex P S k s).perm k l)=P.vertexOwner S k k t m)
    (hSource : P.splitCommonRaw S k s l) (hTarget : P.splitCommonRaw S k t m) :
    occurrenceReadRaw P S k (fun s => (B.installedReindex P S k s).map (z s)) (.bit t k r hr j m) =
      occurrenceReadRaw P S k z (.bit s k r hr i l) := by
  apply P.bitDemand_of_movedOwner S k k r hr (B.installedReindex P S k) z ((B.installedMotion P S gap k).keeps_chart z hz)
  have hS := (B.splitCommon_iff P S k s l).mpr hSource
  have hR := B.firstClassTarget P S k r hr.symm s t i j hP hK hClass
  unfold printedPairEdgeMode
  rw [dite_eq_left hr.symm]
  change (if P.splitCommonRaw S k s _ then
    PrintedPairBitOwner.classCommon (P.firstClassKey S k r hr.symm s _) (P.vertexOwner S k k s _)
    else PrintedPairBitOwner.ordinary _ _) =
    (if P.splitCommonRaw S k t m then
    PrintedPairBitOwner.classCommon (P.firstClassKey S k r hr.symm t j) (P.vertexOwner S k k t m)
    else PrintedPairBitOwner.ordinary _ _)
  rw [ite_eq_left hS,ite_eq_left hTarget,hR,hL]


theorem PairWindowSpec.firstClassKey_singleton_injective {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a)
    (hr : r.1=k.1+1) (s : Bool) (hSingleton : (!(P.privatePart s))=true) :
    Injective (P.firstClassKey S k r hr s) := by
  intro i j h
  have hp := congrArg Prod.fst h
  have hc : firstSuccessorClassOwner (P.classDigitRaw S k r hr s i) =
      firstSuccessorClassOwner (P.classDigitRaw S k r hr s j) := congrArg Prod.snd h
  have hinj : Injective (firstSuccessorClassOwner (o:=P.occurs)
      (singleton:=fun e=> !(P.privatePart e)) (side:=s)) :=
    firstSuccessorClassOwner_singleton hSingleton
  have hd : P.classDigitRaw S k r hr s i = P.classDigitRaw S k r hr s j := hinj hc
  apply (actualPairRankPosition S P k r s).injective
  exact Prod.ext ((scheduleNode S r).physicalParentCode.injective hp)
    ((Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr s))).injective hd)

/-- Installing a first-class packet installs its forced singleton at
the same time, even when the member packets are entirely empty. All
ordinary outgoing bits of that singleton therefore see its actual
target raw index, including the bits to already installed extra
classes. -/
theorem TypedPairFinitePackets.firstClassTarget_forcedSingleton {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (s : Bool) (i j : ℕ) (hSingleton : (!(P.privatePart s))=true)
    (hP : pairRawParentKey P S k r s ((B.installedReindex P S k s).perm r i) =
      pairRawParentKey P S k r s j)
    (hK : (P.firstClassKey S k r hr s i).2.1=(P.firstClassKey S k r hr s j).2.1)
    (hClass : ((P.firstClassKey S k r hr s i).2.2,(P.firstClassKey S k r hr s j).2.2)∈
      (B.firstClasses (pairRawParentKey P S k r s i) (P.firstClassKey S k r hr s i).2.1).graph) :
    (B.installedReindex P S k s).perm r i=j :=
  P.firstClassKey_singleton_injective S k r hr s hSingleton
    (B.firstClassTarget P S k r hr s s i j hP hK hClass)

theorem TypedPairFinitePackets.extraClassCommonBit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q r : Rank a) (h : q.1+1=r.1)
    (hr : r.1=k.1+2) (hq : q.1=k.1+1)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (s : Bool) (i l j m : ℕ) (he : P.extra s=true)
    (hP : pairRawParentKey P S k r s ((B.installedReindex P S k s).perm r i) =
      pairRawParentKey P S k r s j)
    (hClass : ((P.extraClassKey S k r hr s he i).2,(P.extraClassKey S k r hr s he j).2)∈
      (B.extraClasses s (pairRawParentKey P S k r s i)).graph)
    (hLower : (B.installedReindex P S k s).perm q l=m)
    (hShared : (P.classDigitRaw S k q hq s m).1.1=.twoSided) :
    occurrenceReadRaw P S k (fun s => (B.installedReindex P S k s).map (z s)) (.bit s q r h j m) =
      occurrenceReadRaw P S k z (.bit s q r h i l) := by
  apply P.bitDemand_of_movedOwner S k q r h (B.installedReindex P S k) z
    ((B.installedMotion P S gap k).keeps_chart z hz)
  have hR := B.extraClassTarget P S k r hr s he i j hP hClass
  have hn : r.1≠k.1+1 := by
    rw [hr,←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one (k.1+1)).ne.symm
  unfold printedPairEdgeMode
  rw [dite_eq_right hn,dite_eq_left hr,hLower]
  change
    (if hC : P.extra s=true ∧ (P.classDigitRaw S k q hq s m).1.1=.twoSided then
      PrintedPairBitOwner.extraCommon s (P.extraClassKey S k r hr s hC.1 ((B.installedReindex P S k s).perm r i))
        (P.vertexOwner S k q s m)
    else PrintedPairBitOwner.ordinary (P.vertexOwner S k r s ((B.installedReindex P S k s).perm r i))
        (P.vertexOwner S k q s m)) =
    (if hC : P.extra s=true ∧ (P.classDigitRaw S k q hq s m).1.1=.twoSided then
      PrintedPairBitOwner.extraCommon s (P.extraClassKey S k r hr s hC.1 j) (P.vertexOwner S k q s m)
    else PrintedPairBitOwner.ordinary (P.vertexOwner S k r s j) (P.vertexOwner S k q s m))
  simp only [dif_pos (And.intro he hShared)]
  exact congrArg (fun c=>PrintedPairBitOwner.extraCommon s c (P.vertexOwner S k q s m)) hR

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.firstClassTarget
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.bitDemand_of_movedOwner
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.firstClassCommonBit
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.firstClassTarget_forcedSingleton
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.extraClassCommonBit

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

namespace PrintedRawFiniteRead
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

/-- Changes the source coordinates only. Rung-prefix indices transform
as real vertices of their own rank, not as the label of the limit row. -/
def reindexSource (R : PrintedRawFiniteRead L S) (F : RawReindexing (printedDiagramSpec S)) :
    PrintedRawFiniteRead L S :=
  match R with
  | .base r h i j n b => .base r h (F.perm r i) j n b
  | .bit q r h i j l m b => .bit q r h (F.perm r i) j (F.perm q l) m b
  | .path r h i j n l m => .path r h (F.perm r i) j n (F.perm (scheduleLadder L r h n).1 l) m

theorem reindexSource_reads (R : PrintedRawFiniteRead L S) (F : RawReindexing (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) :
    (R.reindexSource F).sourceHolds (F.map x) ↔ R.sourceHolds x := by
  let P : PairWindowSpec := printedRawReaderSpec
  cases R with
  | base r h i j n b =>
    let e := shape_at_base ((printedDiagramSpec S).shape r) h
    change occurrenceReadRaw P S r (fun _ => F.map x) (.base false r h (F.perm r i)) n=b ↔
      occurrenceReadRaw P S r (fun _ => x) (.base false r h i) n=b
    rw [occurrenceReadRaw_base P S r _ false r h _ e,F.cast_map_entry r _ e,
      occurrenceReadRaw_base P S r _ false r h _ e]
    rfl
  | bit q r h i j l m b =>
    obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
    change occurrenceReadRaw P S r (fun _ => F.map x) (.bit false q r h (F.perm r i) (F.perm q l))=b ↔
      occurrenceReadRaw P S r (fun _ => x) (.bit false q r h i l)=b
    rw [occurrenceReadRaw_bit P S r _ false r ⟨q,hq⟩ h _ _ p e,F.cast_map_entry r _ e,
      occurrenceReadRaw_bit P S r _ false r ⟨q,hq⟩ h _ _ p e]
    change (Eq.mp (congrArg Shape.Entry e) (x r i) : ℕ→Bool) ((F.perm q).symm (F.perm q l))=b ↔
      (Eq.mp (congrArg Shape.Entry e) (x r i) : ℕ→Bool) l=b
    rw [Equiv.symm_apply_apply]
  | path r h i j n l m =>
    let e := scheduleShape_limit S r h
    change prefixRead n (S.words r n)
      (occurrenceReadRaw P S r (fun _ => F.map x) (.path false r h (F.perm r i)))=
        F.perm (scheduleLadder L r h n).1 l ↔
      prefixRead n (S.words r n) (occurrenceReadRaw P S r (fun _ => x) (.path false r h i))=l
    rw [occurrenceReadRaw_path P S r _ false r h _ _ _ e,F.cast_map_entry r _ e,
      occurrenceReadRaw_path P S r _ false r h _ _ _ e]
    change prefixRead n (S.words r n) (F.paths r h (scheduleLadder L r h) (S.words r) e
      (Eq.mp (congrArg Shape.Entry e) (x r i)))=F.perm (scheduleLadder L r h n).1 l ↔ _
    rw [F.path]
    exact (F.perm (scheduleLadder L r h n).1).injective.eq_iff

theorem reindexSource_target_iff (R : PrintedRawFiniteRead L S) (F : RawReindexing (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) :
    (R.reindexSource F).targetHolds x ↔ R.targetHolds x := by cases R <;> rfl

end PrintedRawFiniteRead
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedRawFiniteRead.reindexSource_reads

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem PrintedRawFiniteRead.reassignSource_reindexSource {L : LadderSystem.{u}}
    {a : Ordinal.{u}} {S : PrintedSchedule L a} (R : PrintedRawFiniteRead L S)
    (F : RawReindexing (printedDiagramSpec S)) (pick : Rank a→ℕ→ℕ) :
    (R.reassignSource pick).reindexSource F=R.reassignSource (fun r i=>F.perm r (pick r i)) := by
  cases R <;> rfl

/-- Original corpus lookup scores give the exact closed chart test
after the numerical owner normalization and then the packet motion.
The reindexing also transports the separately tracked rung indices. -/
theorem PairWindowSpec.certifyFromOriginalCorpusRequests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (hz : P.PhysicalPairCompatible S k (fun s=>(F s).map (x s)))
    (C : TypedPairFinitePackets a) (U : Set (P.ExactPairChart S k))
    (W : Bool→List (PrintedRawFiniteRead L S)) (pick : Bool→Rank a→ℕ→ℕ)
    (hU : ∀ d, (∀ s q, q∈W s → q.targetHolds (P.exactChartDiagram S k s d))→d∈U)
    (hMatches : ∀ s q, q∈W s → ∀ t∈q.targetSlots,
      C.stableVertex P S k t.1 s ((F s).perm t.1 (pick s t.1 t.2)) t.2)
    (scores : ∀ s q, q∈W s → (q.reassignSource (pick s)).sourceHolds (x s)) :
    P.testsFromFiniteStage S k (fun s=>(F s).map (x s)) U C := by
  refine P.certifyFromPlacedChartRequests S gap k _ hz C U W
    (fun s r i=>(F s).perm r (pick s r i)) hU hMatches ?_
  intro s q hq
  rw [←q.reassignSource_reindexSource (F s) (pick s)]
  exact ((q.reassignSource _).reindexSource_reads (F s) (x s)).2 (scores s q hq)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.certifyFromOriginalCorpusRequests

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem PrintedRawFiniteRead.reassignSource_congr_onSlots {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (q : PrintedRawFiniteRead L S) (f g : Rank a→ℕ→ℕ)
    (he : ∀ t∈q.targetSlots,f t.1 t.2=g t.1 t.2) :
    q.reassignSource f=q.reassignSource g := by
  cases q with
  | base r hr i j n b =>
    exact congrArg (fun v=>PrintedRawFiniteRead.base r hr v j n b) (he (r,j) (by simp [targetSlots]))
  | bit q r hr i j l m b =>
    exact congrArg₂ (fun u v=>PrintedRawFiniteRead.bit q r hr u j v m b)
      (he (r,j) (by simp [targetSlots])) (he (q,m) (by simp [targetSlots]))
  | path r h i j n l m =>
    exact congrArg₂ (fun u v=>PrintedRawFiniteRead.path r h u j n v m)
      (he (r,j) (by simp [targetSlots])) (he ((scheduleLadder L r h n).1,m) (by simp [targetSlots]))

structure PrintedActualChartFiniteState {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a))) where
  packet : TypedPairFinitePackets a
  finite : packet.facts.Finite
  pick : Bool→Rank a→ℕ→ℕ
  placed : ∀ b r j,(⟨b,r,j⟩ : PrintedRawPairSource)∈A →
    packet.stableVertex P S k r b ((F b).perm r (pick b r j)) j
  scores : ∀ b q,q∈W b → (∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈A) →
    (q.reassignSource (pick b)).sourceHolds (x b)

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)}

theorem picked_eq_of_retained_packet {A : Finset (PrintedRawPairSource (a:=a))}
    (A₀ : PrintedActualChartFiniteState P S k x F W A)
    (C : TypedPairFinitePackets a) (hC : C.Includes A₀.packet)
    (b : Bool) (r : Rank a) (j i : ℕ) (ha : (⟨b,r,j⟩ : PrintedRawPairSource)∈A)
    (hi : C.stableVertex P S k r b ((F b).perm r i) j) : i=A₀.pick b r j := by
  apply ((F b).perm r).injective
  apply ((C.installedReindex P S k b).perm r).injective
  exact (hi C (fun _=>Finset.Subset.refl _)).trans ((A₀.placed b r j ha) C hC).symm

/-- When one finite placement batch is installed, only observations
whose last required endpoint has just been placed need new checks. -/
def extendWithNewChecks {A D : Finset (PrintedRawPairSource (a:=a))}
    (A₀ : PrintedActualChartFiniteState P S k x F W A)
    (C : TypedPairFinitePackets a) (hC : C.Includes A₀.packet) (hf : C.facts.Finite)
    (pick : Bool→Rank a→ℕ→ℕ)
    (hPlaced : ∀ b r j,(⟨b,r,j⟩ : PrintedRawPairSource)∈A∪D →
      C.stableVertex P S k r b ((F b).perm r (pick b r j)) j)
    (hNew : ∀ b q,q∈W b → (∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈A∪D) →
      ¬ (∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈A) →
      (q.reassignSource (pick b)).sourceHolds (x b)) :
    PrintedActualChartFiniteState P S k x F W (A∪D) where
  packet := C
  finite := hf
  pick := pick
  placed := hPlaced
  scores := by
    intro b q hq hv
    by_cases hOld : ∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈A
    · have he := q.reassignSource_congr_onSlots (pick b) (A₀.pick b) (fun v h=>
        A₀.picked_eq_of_retained_packet C hC b v.1 v.2 (pick b v.1 v.2)
          (hOld v h) (hPlaced b v.1 v.2 (hv v h)))
      rw [he]
      exact A₀.scores b q hq hOld
    · exact hNew b q hq hv hOld

theorem certifies {A : Finset (PrintedRawPairSource (a:=a))}
    (A₀ : PrintedActualChartFiniteState P S k x F W A)
    (gap : PrintedWidthTwo (L:=L) a) (hz : P.PhysicalPairCompatible S k (fun b=>(F b).map (x b)))
    (U : Set (P.ExactPairChart S k))
    (covered : ∀ b q,q∈W b → ∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈A)
    (hU : ∀ d, (∀ b q,q∈W b → q.targetHolds (P.exactChartDiagram S k b d))→d∈U) :
    P.testsFromFiniteStage S k (fun s=>(F s).map (x s)) U A₀.packet := by
  apply P.certifyFromOriginalCorpusRequests S gap k x F hz A₀.packet U W A₀.pick hU
  · intro b q hq v hv
    exact A₀.placed b v.1 v.2 (covered b q hq v hv)
  · intro b q hq
    exact A₀.scores b q hq (covered b q hq)

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.certifies

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 4800000

structure PrintedFiniteSiblingClosure (a : Ordinal.{u}) where
  links : PrintedRawPairSource (a:=a)→PrintedRawPairSource (a:=a)→Prop
  refl : ∀ d,links d d
  trans : ∀ {d e f},links d e→links e f→links d f
  sameRank : ∀ {d e},links d e→d.rank=e.rank
  finite : ∀ d,{e | links d e}.Finite

namespace PrintedFiniteSiblingClosure

theorem closeOne {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (K : PrintedFiniteSiblingClosure a) (r : Rank a) (b : Bool) (i : ℕ) :
    ∃ R : Finset (PrintedRawPairSource (a:=a)),
      ⟨b,r,i⟩∈R ∧
      (∀ d∈R,∀ e,K.links d e→e∈R) ∧
      (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈R) := by
  revert b i
  induction r using (InvImage.wf (fun r : Rank a=>r.1) wellFounded_lt).induction with
  | h r ih =>
    intro b i
    let d : PrintedRawPairSource (a:=a) := ⟨b,r,i⟩
    let family := (K.finite d).toFinset
    have initial (e : PrintedRawPairSource (a:=a)) : e∈family ↔ K.links d e := Set.Finite.mem_toFinset _
    have next (e : family) : ∃ Q : Finset (PrintedRawPairSource (a:=a)),
        (∀ p : ParentSpec e.1.rank,(scheduleNode S e.1.rank).parent=some p →
          ⟨e.1.side,p.rank.1,p.parent e.1.index⟩∈Q) ∧
        (∀ d∈Q,∀ e,K.links d e→e∈Q) ∧
        (∀ d∈Q,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
          ⟨d.side,p.rank.1,p.parent d.index⟩∈Q) := by
      cases hp : (scheduleNode S e.1.rank).parent with
      | none => exact ⟨∅,by simp,by simp,by simp⟩
      | some p =>
        have hRank : e.1.rank=r := (K.sameRank ((initial e.1).1 e.2)).symm
        have hpLess := p.rank.2.trans_eq (congrArg Subtype.val hRank)
        obtain ⟨Q,hQ,hOwn,hAnc⟩ := ih p.rank.1 hpLess e.1.side (p.parent e.1.index)
        refine ⟨Q,?_,hOwn,hAnc⟩
        intro w hw
        have he := Option.some.inj hw
        subst w
        exact hQ
    choose bank pBank ownBank ancBank using next
    let R := family ∪ family.attach.biUnion bank
    refine ⟨R,Finset.mem_union_left _ ((initial d).2 (K.refl d)),?_,?_⟩
    · intro e he f hf
      rcases Finset.mem_union.mp he with h|h
      · exact Finset.mem_union_left _ ((initial f).2 (K.trans ((initial e).1 h) hf))
      · obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,ownBank j _ he _ hf⟩)
    · intro e he p hp
      rcases Finset.mem_union.mp he with h|h
      · let e' : family := ⟨e,h⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e',Finset.mem_attach _ _,pBank e' p hp⟩)
      · obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,ancBank j _ he p hp⟩)

theorem closeFinite {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (K : PrintedFiniteSiblingClosure a)
    (Q : List (PrintedRawPairSource (a:=a))) :
    ∃ R : Finset (PrintedRawPairSource (a:=a)),
      (∀ d∈Q,d∈R) ∧
      (∀ d∈R,∀ e,K.links d e→e∈R) ∧
      (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈R) := by
  induction Q with
  | nil => exact ⟨∅,by simp,by simp,by simp⟩
  | cons d tl ih =>
    obtain ⟨Q,hQ,hO,hA⟩ := closeOne S K d.rank d.side d.index
    obtain ⟨R,hR,hO',hA'⟩ := ih
    refine ⟨Q∪R,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|ht
      · exact Finset.mem_union_left _ (by cases u;exact hQ)
      · exact Finset.mem_union_right _ (hR u ht)
    · intro u hu e he
      rcases Finset.mem_union.mp hu with hu|hu
      · exact Finset.mem_union_left _ (hO u hu e he)
      · exact Finset.mem_union_right _ (hO' u hu e he)
    · intro u hu p hp
      rcases Finset.mem_union.mp hu with hu|hu
      · exact Finset.mem_union_left _ (hA u hu p hp)
      · exact Finset.mem_union_right _ (hA' u hu p hp)

end PrintedFiniteSiblingClosure

namespace PrintedRawPairSource

def SameOwner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d e : PrintedRawPairSource (a:=a)) : Prop :=
  d.rank=e.rank ∧ P.vertexOwner S k d.rank d.side d.index=P.vertexOwner S k e.rank e.side e.index

theorem ownerFamilyFinite {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) : {e | SameOwner S P k d e}.Finite := by
  refine Set.Finite.of_injOn (f:=PrintedRawPairSource.side) (t:=Set.univ) ?_ ?_ (Set.toFinite _)
  · exact fun _ _=>mem_univ _
  · intro x hx y hy hSide
    have hr : x.rank=y.rank := hx.1.symm.trans hy.1
    have hO := hx.2.symm.trans hy.2
    rw [←hr,←hSide] at hO
    have he := (P.vertexOwner_injectiveOnSide S k x.rank x.side) hO
    rcases x with ⟨b,s,i⟩
    rcases y with ⟨c,t,j⟩
    cases hr
    cases hSide
    cases he
    rfl

def ForcedFirstSingleton {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d e : PrintedRawPairSource (a:=a)) : Prop :=
  ∃ hd : d.rank.1=k.1+1, ∃ he : e.rank.1=k.1+1, (!(P.privatePart e.side))=true ∧
    P.firstClassKey S k d.rank hd d.side d.index=P.firstClassKey S k e.rank he e.side e.index

theorem sameOwner_atFirst_eq {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    {d e : PrintedRawPairSource (a:=a)} (hd : d.rank.1=k.1+1) (he : SameOwner S P k d e) : d=e := by
  obtain ⟨hr,hO⟩ := he
  have hd' : k.1<d.rank.1 := (lt_add_one _).trans_eq hd.symm
  have he' : k.1<e.rank.1 := hd'.trans_eq (congrArg Subtype.val hr)
  have hd'' : d.rank≠k := fun h=>hd'.ne (congrArg Subtype.val h).symm
  have he'' : e.rank≠k := fun h=>he'.ne (congrArg Subtype.val h).symm
  simp only [PairWindowSpec.vertexOwner,hd'.not_gt,he'.not_gt,hd'',he'',ite_false] at hO
  obtain ⟨hb,hi⟩ := PrintedVertexOwner.side.inj hO
  cases d
  cases e
  cases hb
  cases hr
  cases hi
  rfl

theorem forcedFirstSingleton_finite {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) : {e | ForcedFirstSingleton S P k d e}.Finite := by
  refine Set.Finite.of_injOn (f:=PrintedRawPairSource.side) (t:=Set.univ) ?_ ?_ (Set.toFinite _)
  · exact fun _ _=>mem_univ _
  · intro x hx y hy hb
    rcases hx with ⟨ha,hx,hSX,hKX⟩
    rcases hy with ⟨ha',hy,hSY,hKY⟩
    have hr : x.rank=y.rank := Subtype.ext (hx.trans hy.symm)
    have hK : P.firstClassKey S k x.rank hx x.side x.index=P.firstClassKey S k y.rank hy y.side y.index :=
      hKX.symm.trans hKY
    rcases x with ⟨b,r,i⟩
    rcases y with ⟨c,t,j⟩
    dsimp only at hb hr
    subst c
    subst t
    have hi := (P.firstClassKey_singleton_injective S k r hx b hSX) hK
    change i=j at hi
    subst j
    rfl

end PrintedRawPairSource

def printedOwnerAndForcedSingletonClosure {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) : PrintedFiniteSiblingClosure a where
  links := fun d e=>d.SameOwner S P k e ∨ d.ForcedFirstSingleton S P k e
  refl := fun d=>Or.inl ⟨rfl,rfl⟩
  trans := by
    intro d e f h h'
    rcases h with h|⟨hd,he,hs,h⟩ <;> rcases h' with h'|⟨he',hf,hs',h'⟩
    · exact Or.inl ⟨h.1.trans h'.1,h.2.trans h'.2⟩
    · have eq := PrintedRawPairSource.sameOwner_atFirst_eq S P k he' ⟨h.1.symm,h.2.symm⟩
      subst e
      exact Or.inr ⟨he',hf,hs',h'⟩
    · have eq := PrintedRawPairSource.sameOwner_atFirst_eq S P k he h'
      subst f
      exact Or.inr ⟨hd,he,hs,h⟩
    · exact Or.inr ⟨hd,hf,hs',h.trans h'⟩
  sameRank := by
    intro d e h
    rcases h with h|⟨hd,he,_,_⟩
    · exact h.1
    · exact Subtype.ext (hd.trans he.symm)
  finite := fun d=>(d.ownerFamilyFinite S P k).union (d.forcedFirstSingleton_finite S P k)

/-- The literal raw demand closure includes address predecessors,
the other incarnation of every shared vertex, and the compelled
singleton of every requested first-class type. -/
theorem printedFiniteRawRequest_closure_with_forcedSingletons {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (W : Bool→List (PrintedRawFiniteRead L S)) :
    ∃ R : Finset (PrintedRawPairSource (a:=a)),
      (∀ b q,q∈W b → ∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈R) ∧
      (∀ d∈R,∀ e,d.SameOwner S P k e→e∈R) ∧
      (∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e→e∈R) ∧
      (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈R) := by
  let Q : List (PrintedRawPairSource (a:=a)) :=
    [false,true].flatMap (fun b=>(W b).flatMap (fun q=>q.targetSlots.map (fun v=>⟨b,v.1,v.2⟩)))
  obtain ⟨R,hR,hOwn,hAnc⟩ := (printedOwnerAndForcedSingletonClosure S P k).closeFinite S Q
  refine ⟨R,?_,fun d hd e he=>hOwn d hd e (Or.inl he),fun d hd e he=>hOwn d hd e (Or.inr he),hAnc⟩
  intro b q hq v hv
  apply hR
  exact List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem hv⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedFiniteRawRequest_closure_with_forcedSingletons

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

inductive PrintedChartSlotDemand (a : Ordinal.{u})
  | vertex (r : Rank a) (key : PrintedVertexOwner)
  | first (r : Rank a) (key : PrintedFirstClassKey)
  | extra (r : Rank a) (b : Bool) (key : ℕ×ℕ)

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def rank : PrintedChartSlotDemand a→Rank a
  | .vertex r _ | .first r _ | .extra r _ _ => r

def phase : PrintedChartSlotDemand a→ℕ
  | .vertex .. => 1
  | .first .. | .extra .. => 0

def priority (d : PrintedChartSlotDemand a) : Lex (Ordinal.{u}×ℕ) :=
  toLex (d.rank.1,d.phase)

def firstDemand (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) (h : d.rank.1=k.1+1) : PrintedChartSlotDemand a :=
  .first d.rank (P.firstClassKey S k d.rank h d.side d.index)

def extraDemand (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) (h : d.rank.1=k.1+2) (hb : P.extra d.side=true) :
    PrintedChartSlotDemand a :=
  .extra d.rank d.side (P.extraClassKey S k d.rank h d.side hb d.index)

def principal (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) : PrintedChartSlotDemand a :=
  if h : d.rank.1=k.1+1 ∧ (!(P.privatePart d.side))=true then firstDemand S P k d h.1
  else .vertex d.rank (P.vertexOwner S k d.rank d.side d.index)

def demands (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) : List (PrintedChartSlotDemand a) :=
  principal S P k d ::
    if h : d.rank.1=k.1+1 then [firstDemand S P k d h]
    else if h' : d.rank.1=k.1+2 ∧ P.extra d.side=true then [extraDemand S P k d h'.1 h'.2]
    else []

theorem principal_rank (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) : (principal S P k d).rank=d.rank := by
  unfold principal
  split_ifs <;> rfl

theorem firstMember_class_first (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) (h : d.rank.1=k.1+1) (hd : (!(P.privatePart d.side))=false) :
    (firstDemand S P k d h).priority<(principal S P k d).priority := by
  dsimp only [principal]
  rw [dif_neg (fun g=>Bool.false_ne_true (hd.symm.trans g.2))]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,Nat.zero_lt_one⟩)

theorem extraMember_class_first (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) (h : d.rank.1=k.1+2) (hb : P.extra d.side=true) :
    (extraDemand S P k d h hb).priority<(principal S P k d).priority := by
  have he : k.1+1<d.rank.1 := by rw [h,←one_add_one_eq_two,←add_assoc];exact lt_add_one _
  dsimp only [principal]
  rw [dif_neg (fun g=>he.ne g.1.symm)]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,Nat.zero_lt_one⟩)

theorem principal_before_at_lower_rank (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d e : PrintedRawPairSource (a:=a)) (h : d.rank.1<e.rank.1) :
    (principal S P k d).priority<(principal S P k e).priority := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  left
  rw [principal_rank,principal_rank]
  exact h

/-- Actual finite chronological demand order. A singleton is part of
its class action, not a second unguarded free member action. Other
members follow their corresponding class; actual ancestors and
rung vertices have strictly earlier priority. -/
theorem existsChronologicalPlan (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R : Finset (PrintedRawPairSource (a:=a))) :
    ∃ l : List (PrintedChartSlotDemand a),l.Nodup ∧
      (∀ d,d∈l↔∃ e∈R,d∈demands S P k e) ∧
      ∀ d e,d∈l→e∈l→d.priority<e.priority →
        ∃ i j : Fin l.length, i<j ∧ l.get i=d ∧ l.get j=e := by
  let xs := (R.toList.flatMap (demands S P k)).toFinset.toList
  let cmp := fun d e : PrintedChartSlotDemand a=>decide (d.priority≤e.priority)
  let l := xs.mergeSort cmp
  have hperm := List.mergeSort_perm xs cmp
  have hSorted : l.Pairwise (fun d e=>d.priority≤e.priority) := by
    apply (List.pairwise_mergeSort (le:=cmp) ?_ ?_ xs).imp
    · exact fun h=>of_decide_eq_true h
    · exact fun a b c hab hbc=>decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    · intro a b
      rcases le_total a.priority b.priority with h|h
      · simp [cmp,h]
      · simp [cmp,h]
  have hn : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  refine ⟨l,hn,?_,?_⟩
  · intro d
    simpa only [xs,Finset.mem_toList,List.mem_toFinset,List.mem_flatMap] using hperm.mem_iff (a:=d)
  · intro d e hd he hlt
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp he
    refine ⟨i,j,?_,hi,hj⟩
    rcases lt_trichotomy i j with h|h|h
    · exact h
    · subst j
      have de : d = e := hi.symm.trans hj
      exact ((ne_of_lt hlt) (congrArg priority de)).elim
    · have rev := hSorted.rel_get_of_lt h
      rw [hi,hj] at rev
      exact ((not_le_of_gt hlt) rev).elim

end PrintedChartSlotDemand
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.existsChronologicalPlan

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem principal_mem (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) : principal S P k d∈demands S P k d := by
  simp [demands]

theorem firstDemand_mem (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) (h : d.rank.1=k.1+1) :
    firstDemand S P k d h∈demands S P k d := by
  simp [demands,h]

theorem extraDemand_mem (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d : PrintedRawPairSource (a:=a)) (h : d.rank.1=k.1+2) (hb : P.extra d.side=true) :
    extraDemand S P k d h hb∈demands S P k d := by
  simp [demands,h,hb]

/-- The upper owner of a chart bit is an action, not necessarily a member
slot. In the two shared cases it is already read when the class is installed.
For an ordinary edge incident with a forced singleton, the class action
does double duty, placing the singleton and fixing its ordinary edges. -/
def bitUpper (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (h : q.1+1=r.1) (s : Bool) (i j : ℕ) : PrintedChartSlotDemand a :=
  match printedPairEdgeMode k q r h with
  | .ordinary => principal S P k ⟨s,r,i⟩
  | .first hr _ =>
    if P.splitCommonRaw S k s j then firstDemand S P k ⟨s,r,i⟩ hr
    else principal S P k ⟨s,r,i⟩
  | .extra hr hq =>
    if e : P.extra s=true ∧ (P.classDigitRaw S k q hq s j).1.1 = .twoSided then
      extraDemand S P k ⟨s,r,i⟩ hr e.1
    else principal S P k ⟨s,r,i⟩

theorem bitUpper_mem (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (h : q.1+1=r.1) (s : Bool) (i j : ℕ) :
    bitUpper S P k q r h s i j∈demands S P k ⟨s,r,i⟩ := by
  unfold bitUpper
  split
  · exact principal_mem S P k _
  · split
    · exact firstDemand_mem S P k _ _
    · exact principal_mem S P k _
  · split
    · exact extraDemand_mem S P k _ _ _
    · exact principal_mem S P k _

theorem bitUpper_rank (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (h : q.1+1=r.1) (s : Bool) (i j : ℕ) :
    (bitUpper S P k q r h s i j).rank=r := by
  unfold bitUpper
  split
  · exact principal_rank S P k _
  · split
    · rfl
    · exact principal_rank S P k _
  · split
    · rfl
    · exact principal_rank S P k _

theorem bitLower_beforeUpper (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (h : q.1+1=r.1) (s : Bool) (i j : ℕ) :
    (principal S P k ⟨s,q,j⟩).priority<(bitUpper S P k q r h s i j).priority := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  left
  rw [principal_rank,bitUpper_rank]
  change q.1<r.1
  rw [←h]
  exact lt_add_one _

theorem same_bitOwner_same_target (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k q r : Rank a) (h : q.1+1=r.1)
    (x : P.ExactPairChart S k) (s t : Bool) (i j m n : ℕ)
    (e : P.bitOwner S k q r (printedPairEdgeMode k q r h) s i j =
      P.bitOwner S k q r (printedPairEdgeMode k q r h) t m n) :
    occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b x) (.bit s q r h i j) =
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b x) (.bit t q r h m n) := by
  let U := PrintedPairOccurrence.bit s q r h i j
  let V := PrintedPairOccurrence.bit t q r h m n
  have ee : P.occurrenceOwner S k U=P.occurrenceOwner S k V :=
    congrArg (PrintedPairOwner.bit r) e
  have hh : congrArg PrintedPairOwner.Fibre ee = (rfl : Bool=Bool) := Subsingleton.elim _ _
  have eq := P.rawPairCompatible_of_chart S k x U V ee
  have hc : Eq.mp (congrArg PrintedPairOwner.Fibre ee)
       (occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b x) U) =
       occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b x) U :=
    congrArg (fun e : Bool=Bool=>Eq.mp e
       (occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b x) U)) hh
  exact hc.symm.trans eq

end PrintedChartSlotDemand
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.bitLower_beforeUpper
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.same_bitOwner_same_target

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace TypedPairFinitePackets
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def stableFirstClass (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (s : Bool) (i : ℕ) (j : PrintedFirstClassKey) : Prop :=
  ∀ C : TypedPairFinitePackets a,C.Includes B →
    P.firstClassKey S k r hr s ((C.installedReindex P S k s).perm r i)=j

def stableExtraClass (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+2) (s : Bool) (hs : P.extra s=true) (i : ℕ)
    (j : PrintedExtraClassKey) : Prop :=
  ∀ C : TypedPairFinitePackets a,C.Includes B →
    P.extraClassKey S k r hr s hs ((C.installedReindex P S k s).perm r i)=j

theorem stableFirstClass_of_local (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+1) (s : Bool) (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent i) (p.parent j))
    (hK : (P.firstClassKey S k r hr s i).2.1=(P.firstClassKey S k r hr s j).2.1)
    (hClass : ((P.firstClassKey S k r hr s i).2.2,(P.firstClassKey S k r hr s j).2.2)∈
      (B.firstClasses (pairRawParentKey P S k r s i) (P.firstClassKey S k r hr s i).2.1).graph) :
    B.stableFirstClass P S k r hr s i (P.firstClassKey S k r hr s j) := by
  intro C hCB
  apply C.firstClassTarget P S k r hr s s i j
    (B.parentKey_of_stableParent C hCB P S k r s i j hParent) hK
  exact hCB (.firstClass _ _) hClass

theorem stableExtraClass_of_local (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+2) (s : Bool) (hs : P.extra s=true)
    (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent i) (p.parent j))
    (hClass : ((P.extraClassKey S k r hr s hs i).2,(P.extraClassKey S k r hr s hs j).2)∈
      (B.extraClasses s (pairRawParentKey P S k r s i)).graph) :
    B.stableExtraClass P S k r hr s hs i (P.extraClassKey S k r hr s hs j) := by
  intro C hCB
  apply C.extraClassTarget P S k r hr s hs i j
    (B.parentKey_of_stableParent C hCB P S k r s i j hParent)
  exact hCB (.extraClass _ _) hClass

theorem stableFirstClass_irrel_member (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (hr : r.1=k.1+1) (s t : Bool) (i i' : ℕ) (j : PrintedFirstClassKey)
    (he : P.firstClassKey S k r hr s i=P.firstClassKey S k r hr t i') :
    B.stableFirstClass P S k r hr s i j ↔ B.stableFirstClass P S k r hr t i' j := by
  constructor <;> intro H C hCB
  · exact ((C.firstKey_iff P S gap k r hr s t i i').mpr he).symm.trans (H C hCB)
  · exact ((C.firstKey_iff P S gap k r hr s t i i').mpr he).trans (H C hCB)

theorem stableExtraClass_irrel_member (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (k r : Rank a) (hr : r.1=k.1+2) (s : Bool) (hs : P.extra s=true)
    (i i' : ℕ) (j : PrintedExtraClassKey)
    (he : P.extraClassKey S k r hr s hs i=P.extraClassKey S k r hr s hs i') :
    B.stableExtraClass P S k r hr s hs i j ↔ B.stableExtraClass P S k r hr s hs i' j := by
  constructor <;> intro H C hCB
  · exact ((C.extraKey_iff P S gap k r hr s hs i i').mpr he).symm.trans (H C hCB)
  · exact ((C.extraKey_iff P S gap k r hr s hs i i').mpr he).trans (H C hCB)

/-- Matching a first class fixes the common coordinate for every member
incarnation. It does not silently install any of its nonsingleton members. -/
theorem stableFirstClass_commonTarget (B C : TypedPairFinitePackets a) (hCB : C.Includes B)
    (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k r : Rank a) (hr : k.1+1=r.1)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (s t : Bool) (i l j m n : ℕ)
    (hClass : B.stableFirstClass P S k r hr.symm s i (P.firstClassKey S k r hr.symm t j))
    (hL : B.stableVertex P S k k s l m) (hCommon : P.splitCommonRaw S k s l)
    (hOwner : P.vertexOwner S k k s m=P.vertexOwner S k k t n)
    (hTarget : P.splitCommonRaw S k t n) :
    occurrenceReadRaw P S k (fun b=>(C.installedReindex P S k b).map (z b)) (.bit t k r hr j n) =
      occurrenceReadRaw P S k z (.bit s k r hr i l) := by
  apply P.bitDemand_of_movedOwner S k k r hr (C.installedReindex P S k) z
    ((C.installedMotion P S gap k).keeps_chart z hz)
  have hs := (C.splitCommon_iff P S k s l).mpr hCommon
  unfold printedPairEdgeMode
  rw [dite_eq_left hr.symm]
  change (if P.splitCommonRaw S k s _ then
    PrintedPairBitOwner.classCommon (P.firstClassKey S k r hr.symm s _) (P.vertexOwner S k k s _)
    else PrintedPairBitOwner.ordinary _ _) =
    (if P.splitCommonRaw S k t n then
      PrintedPairBitOwner.classCommon (P.firstClassKey S k r hr.symm t j) (P.vertexOwner S k k t n)
    else PrintedPairBitOwner.ordinary _ _)
  rw [ite_eq_left hs,ite_eq_left hTarget,hClass C hCB,hL C hCB,hOwner]

theorem stableVertex_of_stableSingleton (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+1) (s : Bool) (i j : ℕ)
    (hs : (!(P.privatePart s))=true)
    (h : B.stableFirstClass P S k r hr s i (P.firstClassKey S k r hr s j)) :
    B.stableVertex P S k r s i j :=
  fun C hCB=>P.firstClassKey_singleton_injective S k r hr s hs (h C hCB)

theorem stableExtraClass_commonTarget (B C : TypedPairFinitePackets a) (hCB : C.Includes B)
    (P : PairWindowSpec) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k q r : Rank a) (h : q.1+1=r.1)
    (hr : r.1=k.1+2) (hq : q.1=k.1+1)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (s : Bool) (i l j m : ℕ) (he : P.extra s=true)
    (hClass : B.stableExtraClass P S k r hr s he i (P.extraClassKey S k r hr s he j))
    (hLower : B.stableVertex P S k q s l m)
    (hShared : (P.classDigitRaw S k q hq s m).1.1=.twoSided) :
    occurrenceReadRaw P S k (fun s => (C.installedReindex P S k s).map (z s)) (.bit s q r h j m) =
      occurrenceReadRaw P S k z (.bit s q r h i l) := by
  apply P.bitDemand_of_movedOwner S k q r h (C.installedReindex P S k) z
    ((C.installedMotion P S gap k).keeps_chart z hz)
  have hn : r.1≠k.1+1 := by
    rw [hr,←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one (k.1+1)).ne.symm
  unfold printedPairEdgeMode
  rw [dite_eq_right hn,dite_eq_left hr,hLower C hCB]
  change
    (if hC : P.extra s=true ∧ (P.classDigitRaw S k q hq s m).1.1=.twoSided then
      PrintedPairBitOwner.extraCommon s (P.extraClassKey S k r hr s hC.1 ((C.installedReindex P S k s).perm r i))
        (P.vertexOwner S k q s m)
    else PrintedPairBitOwner.ordinary (P.vertexOwner S k r s ((C.installedReindex P S k s).perm r i))
        (P.vertexOwner S k q s m)) =
    (if hC : P.extra s=true ∧ (P.classDigitRaw S k q hq s m).1.1=.twoSided then
      PrintedPairBitOwner.extraCommon s (P.extraClassKey S k r hr s hC.1 j) (P.vertexOwner S k q s m)
    else PrintedPairBitOwner.ordinary (P.vertexOwner S k r s j) (P.vertexOwner S k q s m))
  simp only [dite_eq_left (And.intro he hShared)]
  exact congrArg (fun c=>PrintedPairBitOwner.extraCommon s c (P.vertexOwner S k q s m)) (hClass C hCB)

theorem stableVertices_bitTarget (B C : TypedPairFinitePackets a) (hCB : C.Includes B)
    (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k q r : Rank a) (h : q.1+1=r.1)
    (z : Bool→Diagram (printedDiagramSpec S))
    (s : Bool) (i j l m : ℕ)
    (hUpper : B.stableVertex P S k r s i j) (hLower : B.stableVertex P S k q s l m) :
    occurrenceReadRaw P S k (fun s => (C.installedReindex P S k s).map (z s)) (.bit s q r h j m) =
      occurrenceReadRaw P S k z (.bit s q r h i l) := by
  rw [←hUpper C hCB,←hLower C hCB]
  exact P.readBit_movetoImage S k q r h (C.installedReindex P S k) z s i l

end TypedPairFinitePackets
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableFirstClass_of_local
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableExtraClass_of_local
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableFirstClass_commonTarget
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableExtraClass_commonTarget
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableVertex_of_stableSingleton

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace PrintedRawFiniteRead
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def centeredRung (x : Diagram (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (j n : ℕ) : ℕ :=
  prefixRead n (S.words r n)
    (occurrenceReadRaw printedRawReaderSpec S r (fun _=>x) (.path false r hr j))

def withEarlierRungs (x : Diagram (printedDiagramSpec S)) :
    PrintedRawFiniteRead L S→List (PrintedRawFiniteRead L S)
  | R@(.base ..) | R@(.bit ..) => [R]
  | R@(.path r hr _ j n _ _) =>
    R::(List.range n).map (fun d=>
      .path r hr j j d (centeredRung x r hr j d) (centeredRung x r hr j d))

theorem mem_withEarlierRungs (x : Diagram (printedDiagramSpec S)) (R : PrintedRawFiniteRead L S) :
    R∈R.withEarlierRungs x := by
  cases R <;> simp [withEarlierRungs]

theorem withEarlierRungs_targetHolds (x : Diagram (printedDiagramSpec S))
    (R : PrintedRawFiniteRead L S) (h : R.targetHolds x) :
    ∀ U∈R.withEarlierRungs x,U.targetHolds x := by
  intro U hu
  cases R with
  | base | bit =>
    simp only [withEarlierRungs,List.mem_singleton] at hu
    rwa [hu]
  | path r hr i j n l m =>
    simp only [withEarlierRungs,List.mem_cons,List.mem_map,List.mem_range] at hu
    rcases hu with e|⟨k,hk,e⟩
    · rwa [e]
    · subst U
      rfl

theorem withEarlierRungs_requests_every_earlier (x : Diagram (printedDiagramSpec S))
    (r : Rank a) (hr : IsSuccLimit r.1) (i j n l m d : ℕ)
    (h : (PrintedRawFiniteRead.path r hr i j n l m : PrintedRawFiniteRead L S).targetHolds x)
    (hd : d≤n) :
    ∃ U∈(PrintedRawFiniteRead.path r hr i j n l m : PrintedRawFiniteRead L S).withEarlierRungs x,
      ((scheduleLadder L r hr d).1,centeredRung x r hr j d)∈U.targetSlots := by
  rcases lt_or_eq_of_le hd with hd|rfl
  · refine ⟨.path r hr j j d (centeredRung x r hr j d) (centeredRung x r hr j d),?_,?_⟩
    · simp only [withEarlierRungs,List.mem_cons,List.mem_map,List.mem_range]
      exact Or.inr ⟨d,hd,rfl⟩
    · simp [targetSlots]
  · refine ⟨.path r hr i j d l m,mem_withEarlierRungs x _,?_⟩
    simp only [targetSlots,List.mem_cons]
    exact Or.inr (Or.inl (congrArg (fun v=>((scheduleLadder L r hr d).1,v)) h))

end PrintedRawFiniteRead

theorem PairWindowSpec.finiteChart_fullEarlierRungs {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (d : P.ExactPairChart S k)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hW : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b d)) :
    ∃ W' : Bool→List (PrintedRawFiniteRead L S),
      (∀ b R,R∈W b→R∈W' b) ∧
      (∀ b R,R∈W' b→R.targetHolds (P.exactChartDiagram S k b d)) ∧
      (∀ b r hr i j n l m,(PrintedRawFiniteRead.path r hr i j n l m : PrintedRawFiniteRead L S)∈W b →
        ∀ e≤n,∃ U∈W' b,((scheduleLadder L r hr e).1,
          PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b d) r hr j e)∈U.targetSlots) := by
  let x := fun b=>P.exactChartDiagram S k b d
  let W' := fun b=>(W b).flatMap (PrintedRawFiniteRead.withEarlierRungs (x b))
  refine ⟨W',?_,?_,?_⟩
  · intro b R hR
    exact List.mem_flatMap.mpr ⟨R,hR,PrintedRawFiniteRead.mem_withEarlierRungs _ _⟩
  · intro b U hU
    obtain ⟨R,hR,hUR⟩ := List.mem_flatMap.mp hU
    exact PrintedRawFiniteRead.withEarlierRungs_targetHolds (x b) R (hW b R hR) U hUR
  · intro b r hr i j n l m hR e he
    obtain ⟨U,hU,hSlot⟩ := PrintedRawFiniteRead.withEarlierRungs_requests_every_earlier
      (x b) r hr i j n l m e (hW b _ hR) he
    exact ⟨U,List.mem_flatMap.mpr ⟨_,hR,hU⟩,hSlot⟩

theorem PrintedChartSlotDemand.rung_before_limit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : IsSuccLimit r.1)
    (s : Bool) (i j n : ℕ) :
    (principal S P k ⟨s,(scheduleLadder L r hr n).1,i⟩).priority<
      (principal S P k ⟨s,r,j⟩).priority :=
  principal_before_at_lower_rank S P k _ _ (scheduleLadder L r hr n).2

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.finiteChart_fullEarlierRungs
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.rung_before_limit

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace PrintedRawFiniteRead
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def reverseSlots : PrintedRawFiniteRead L S→PrintedRawFiniteRead L S
  | .base r h i j n b => .base r h j i n b
  | .bit q r h i j l m b => .bit q r h j i m l b
  | .path r h i j n l m => .path r h j i n m l

theorem reverseSlots_source (R : PrintedRawFiniteRead L S) (x : Diagram (printedDiagramSpec S)) :
    R.reverseSlots.sourceHolds x ↔ R.targetHolds x := by cases R <;> rfl

theorem reverseSlots_target (R : PrintedRawFiniteRead L S) (x : Diagram (printedDiagramSpec S)) :
    R.reverseSlots.targetHolds x ↔ R.sourceHolds x := by cases R <;> rfl

theorem reverseSlots_match (R : PrintedRawFiniteRead L S)
    (G : Rank a→ℕ→ℕ→Prop) :
    R.reverseSlots.respectsMatch (fun r i j=>G r j i) ↔ R.respectsMatch G := by
  cases R <;> rfl

theorem target_after_iff (R : PrintedRawFiniteRead L S) (x : Diagram (printedDiagramSpec S))
    (F : RawReindexing (printedDiagramSpec S))
    (h : R.respectsMatch (fun r i j=>(F.perm r) i=j)) :
    R.targetHolds (F.map x) ↔ R.sourceHolds x := by
  constructor
  · intro H
    apply (R.reverseSlots_target x).mp
    rw [← F.mapInverse x]
    apply R.reverseSlots.forces_target (F.map x) (fun r i j=>(F.perm r) j=i)
      ((R.reverseSlots_match _).mpr h) ((R.reverseSlots_source _).mpr H) F.inverse
    intro r i j hij
    exact (Equiv.symm_apply_eq _).mpr hij.symm
  · exact fun H=>R.forces_target x _ h H F (fun _ _ _ e=>e)

end PrintedRawFiniteRead

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)}

def fromTemporary {A : Finset (PrintedRawPairSource (a:=a))}
    (B C : TypedPairFinitePackets a) (hCB : C.Includes B) (hF : B.facts.Finite)
    (hStable : ∀ b r j,(⟨b,r,j⟩ : PrintedRawPairSource)∈A →
      B.stableVertex P S k r b (((C.installedReindex P S k b).perm r).symm j) j)
    (hTests : ∀ b R,R∈W b→(∀ t∈R.targetSlots,(⟨b,t.1,t.2⟩ : PrintedRawPairSource)∈A) →
       R.targetHolds ((C.installedReindex P S k b).map ((F b).map (x b)))) :
    PrintedActualChartFiniteState P S k x F W A where
  packet := B
  finite := hF
  pick := fun b r j=>((F b).perm r).symm (((C.installedReindex P S k b).perm r).symm j)
  placed := by
    intro b r j hj
    simpa only [Equiv.apply_symm_apply] using hStable b r j hj
  scores := by
    intro b R hR ht
    let p : Rank a→ℕ→ℕ := fun r j=>((F b).perm r).symm (((C.installedReindex P S k b).perm r).symm j)
    have hR₀ : ∀ t∈R.targetSlots,
        ((C.installedReindex P S k b).perm t.1) ((F b).perm t.1 (p t.1 t.2))=t.2 := by
      intro t _
      simp [p]
    have e := (R.reassignSource_respectsMatch (fun r j=>(F b).perm r (p r j))
      (fun r i j=>(C.installedReindex P S k b).perm r i=j)).2 hR₀
    have H := ((R.reassignSource _).target_after_iff ((F b).map (x b)) _ e).mp
      ((R.reassignSource_targetHolds _ _).mpr (hTests b R hR ht))
    rw [← R.reassignSource_reindexSource (F b) p] at H
    exact ((R.reassignSource p).reindexSource_reads (F b) (x b)).mp H

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedRawFiniteRead.target_after_iff
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.fromTemporary
