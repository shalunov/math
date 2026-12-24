import IUPrintedPacketPhysicalAnchorsStock
import IUPrintedLegalFiniteStageInfrastructureStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def PrintedRawPairSource.motionImage {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : Bool→RawReindexing D) (q : PrintedRawPairSource (a:=a)) : PrintedRawPairSource (a:=a) :=
  ⟨q.side,q.rank,(F q.side).perm q.rank q.index⟩

theorem PrintedRawPairSource.motionImage_injective {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : Bool→RawReindexing D) :
    Injective (PrintedRawPairSource.motionImage F) := by
  rintro ⟨s,r,i⟩ ⟨b,q,j⟩ h
  have hs := congrArg PrintedRawPairSource.side h
  have hr := congrArg PrintedRawPairSource.rank h
  change s=b at hs
  change r=q at hr
  subst b
  subst q
  have he := congrArg PrintedRawPairSource.index h
  exact congrArg (fun l => (⟨s,r,l⟩ : PrintedRawPairSource)) ((F s).perm r |>.injective he)

/-- The finite match before entering a dense center is physically
prepared. A previously constrained class contributes a representative
even if its cell had no chosen member. A dormant member contributes
the genuine parent and its class situation, not a fictitious raw index. -/
structure PrintedPacketAnchorFreeze {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (A : Finset (PrintedRawPairSource (a:=a))) where
  C : TypedPairFinitePackets a
  includes : C.Includes B
  finite : C.facts.Finite
  roster : Finset (PrintedRawPairSource (a:=a))
  contains : A ∪ B.rawAnchors S P k hB ⊆ roster
  closedOwner : ∀ d∈roster, ∀ e, d.SameOwner S P k e → e∈roster
  closedSingleton : ∀ d∈roster, ∀ e, d.ForcedFirstSingleton S P k e → e∈roster
  closedParent : ∀ d∈roster, ∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
    ⟨d.side,p.rank.1,p.parent d.index⟩∈roster
  stable : ∀ d∈roster, C.stableVertex P S k d.rank d.side d.index
    ((B.installedReindex P S k d.side).perm d.rank d.index)

theorem printedPreparePacketAnchors {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (A : Finset (PrintedRawPairSource (a:=a))) :
    Nonempty (PrintedPacketAnchorFreeze S P k B hB A) := by
  let Q := (A ∪ B.rawAnchors S P k hB).toList
  obtain ⟨R,hR,hO,hP⟩ := (printedOwnerAndForcedSingletonClosure S P k).closeFinite S Q
  have hParent : ∀ d∈R, ∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      ⟨d.side,p.rank.1,p.parent d.index⟩∈R := hP
  obtain ⟨C,hCB,hFin,hF⟩ := B.freezeTemporaryRawRoster_finite S P k hB R.toList
    (fun d hd p hp => Finset.mem_toList.mpr (hParent d (Finset.mem_toList.mp hd) p hp))
  exact ⟨⟨C,hCB,hFin,R,(fun d hd => hR d (Finset.mem_toList.mpr hd)),
    (fun d hd e he=>hO d hd e (Or.inl he)),(fun d hd e he=>hO d hd e (Or.inr he)),
    hP,(fun d hd D hDC=>hF D hDC d (Finset.mem_toList.mpr hd))⟩⟩

namespace PrintedPacketAnchorFreeze
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
  {P : PairWindowSpec} {k : Rank a} {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
  {A : Finset (PrintedRawPairSource (a:=a))}

def targetRoster (F : PrintedPacketAnchorFreeze S P k B hB A) :
    Finset (PrintedRawPairSource (a:=a)) :=
  F.roster.image (PrintedRawPairSource.motionImage (B.installedReindex P S k))

theorem stable_of_fact (F : PrintedPacketAnchorFreeze S P k B hB A)
    (c : PrintedLocalMatchCell a) (i j : ℕ) (d : PrintedRawPairSource (a:=a))
    (hf : (i,j)∈(B.cell c).graph) (hd : d∈c.rawAnchors S P k i) :
    F.C.stableVertex P S k d.rank d.side d.index
      ((B.installedReindex P S k d.side).perm d.rank d.index) := by
  apply F.stable d
  exact F.contains (Finset.mem_union_right _ (B.rawAnchors_of_fact S P k hB c i j d hf hd))

theorem target_eq (F : PrintedPacketAnchorFreeze S P k B hB A)
    (D : TypedPairFinitePackets a) (hD : D.Includes F.C) :
    F.roster.image (PrintedRawPairSource.motionImage (D.installedReindex P S k))=F.targetRoster := by
  unfold targetRoster
  apply Finset.image_congr
  intro d hd
  exact congrArg (fun i => (⟨d.side,d.rank,i⟩ : PrintedRawPairSource)) (F.stable d hd D hD)

end PrintedPacketAnchorFreeze
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPreparePacketAnchors
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPacketAnchorFreeze.target_eq
