import IUPrintedPairedNewClassExactStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem principal_vertex_iff (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k r : Rank a) (v : PrintedVertexOwner) (d : PrintedRawPairSource (a:=a)) :
    principal S P k d=.vertex r v ↔
      d.rank=r ∧ P.vertexOwner S k d.rank d.side d.index=v ∧
      ¬(d.rank.1=k.1+1 ∧ (!P.privatePart d.side)=true) := by
  by_cases h : d.rank.1=k.1+1 ∧ (!P.privatePart d.side)=true
  · simp [principal,h,firstDemand]
  · unfold principal
    rw [dite_eq_right h]
    simp only [vertex.injEq,h,not_false_eq_true,and_true]

theorem mem_demands_vertex_iff (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k r : Rank a) (v : PrintedVertexOwner) (d : PrintedRawPairSource (a:=a)) :
    .vertex r v∈demands S P k d ↔ principal S P k d=.vertex r v := by
  unfold demands
  split
  · simp [firstDemand,eq_comm]
  · split
    · simp [extraDemand,eq_comm]
    · simp [eq_comm]

/-- A genuine vertex action is either an ordinary physical trial
or a free member of a class that has its own previous action. -/
inductive PhysicalVertexRole (P : PairWindowSpec) (k : Rank a)
    (S : PrintedSchedule L a) (d : PrintedRawPairSource (a:=a)) : Prop
  | prefix : d.rank.1<k.1 → PhysicalVertexRole P k S d
  | sharedSplit : (h : d.rank=k) → P.splitCommonRaw S k d.side d.index → PhysicalVertexRole P k S d
  | privateSplit : (h : d.rank=k) → (j : ℕ) → (P.splitDigitRaw S k d.side d.index).1=Sum.inr j →
      P.privatePart d.side=true → PhysicalVertexRole P k S d
  | firstMember : d.rank.1=k.1+1 → P.privatePart d.side=true → PhysicalVertexRole P k S d
  | extraMember : d.rank.1=k.1+2 → P.extra d.side=true → PhysicalVertexRole P k S d
  | nextOrdinary : d.rank.1=k.1+2 → P.extra d.side=false → PhysicalVertexRole P k S d
  | above : k.1+2<d.rank.1 → PhysicalVertexRole P k S d

theorem physicalVertexRole_of_principal (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k r : Rank a) (v : PrintedVertexOwner) (d : PrintedRawPairSource (a:=a))
    (hd : principal S P k d=.vertex r v) : PhysicalVertexRole P k S d := by
  have hn := (principal_vertex_iff S P k r v d).mp hd |>.2.2
  rcases lt_trichotomy d.rank.1 k.1 with H|H|H
  · exact .prefix H
  · have hh : d.rank=k := Subtype.ext H
    cases hj : (P.splitDigitRaw S k d.side d.index).1 with
    | inl j => exact .sharedSplit hh ⟨j,hj⟩
    | inr j =>
      have hs := (P.splitDigitRaw S k d.side d.index).2
      rw [hj] at hs
      exact .privateSplit hh j hj hs
  · rcases eq_or_lt_of_le (add_one_le_iff.mpr H) with h1|h1
    · refine .firstMember h1.symm ?_
      cases hh : P.privatePart d.side
      · exact (hn ⟨h1.symm,by simp [hh]⟩).elim
      · rfl
    · have h2 : k.1+2≤d.rank.1 := by
        rw [←one_add_one_eq_two,←add_assoc]
        exact add_one_le_iff.mpr h1
      rcases eq_or_lt_of_le h2 with h2|h2
      · cases hE : P.extra d.side
        · exact .nextOrdinary h2.symm hE
        · exact .extraMember h2.symm hE
      · exact .above h2

end PrintedChartSlotDemand

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- The current vertex action places exactly the actual physical
owner fiber, after retaining the earlier active slots. -/
theorem vertex_stage_fiber (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (r : Rank a) (v : PrintedVertexOwner)
    (h : T.order.get n=.vertex r v) :
    ∃ d∈T.R, principal S P k d=.vertex r v ∧ PhysicalVertexRole P k S d ∧
      T.active (n.1+1)=T.active n.1 ∪ T.R.filter (fun e=>d.SameOwner S P k e) := by
  have hMem : .vertex r v∈T.order := List.mem_iff_get.mpr ⟨n,h⟩
  obtain ⟨d,hR,hd⟩ := (T.orderMem _).mp hMem
  have hD := (mem_demands_vertex_iff S P k r v d).mp hd
  refine ⟨d,hR,hD,physicalVertexRole_of_principal S P k r v d hD,?_⟩
  change placedThrough S P k T.R T.A T.order (n.1+1) = _
  rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2]
  ext e
  simp only [active,Finset.mem_union,Finset.mem_filter,h]
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · intro he
    have hd' := (principal_vertex_iff S P k r v d).mp hD
    have he' := (principal_vertex_iff S P k r v e).mp he
    exact ⟨hd'.1.trans he'.1.symm,hd'.2.1.trans he'.2.1.symm⟩
  · intro he
    exact (principal_sameOwner S P k d e he).symm.trans hD

theorem vertex_stage_noop (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (d : PrintedRawPairSource (a:=a))
    (hD : d∈T.active n.1)
    (hFiber : T.active (n.1+1)=T.active n.1 ∪ T.R.filter (fun e=>d.SameOwner S P k e)) :
    ∃ C' : T.Stage (n.1+1), C'.packet.Includes C.packet := by
  have hEq : T.active (n.1+1)=T.active n.1 := by
    rw [hFiber]
    apply Finset.union_eq_left.mpr
    intro e he
    exact (T.active_closed n.1).1 d hD e (Finset.mem_filter.mp he).2
  refine ⟨⟨C.packet,C.finite,C.pick,?_,?_⟩,fun _=>Finset.Subset.refl _⟩
  · rw [hEq]
    exact C.placed
  · rw [hEq]
    exact C.scores

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.physicalVertexRole_of_principal
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.vertex_stage_fiber
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.vertex_stage_noop


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Only these anchors are forced as physical vertices by one
local cell fact. Extra classes never force a member; an old
first-class record forces precisely the singleton-side members,
not its dummy representative on an infinite side. -/
def PrintedLocalMatchCell.realAnchors {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (c : PrintedLocalMatchCell a) (i : ℕ) : List (PrintedRawPairSource (a:=a)) :=
  match c with
  | .prefixCell r p => (.prefixCell r p : PrintedLocalMatchCell a).rawAnchors S P k i
  | .shared p => (.shared p : PrintedLocalMatchCell a).rawAnchors S P k i
  | .privateCell b p => (.privateCell b p : PrintedLocalMatchCell a).rawAnchors S P k i
  | .firstClass p K => ((.firstClass p K : PrintedLocalMatchCell a).rawAnchors S P k i).filter
      fun d=> !(P.privatePart d.side)
  | .firstMember b p K j => (.firstMember b p K j : PrintedLocalMatchCell a).rawAnchors S P k i
  | .extraClass _ _ => []
  | .extraMember b p j => (.extraMember b p j : PrintedLocalMatchCell a).rawAnchors S P k i
  | .ordinary b r p => (.ordinary b r p : PrintedLocalMatchCell a).rawAnchors S P k i

def TypedPairFinitePackets.realRawAnchors {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) : Finset (PrintedRawPairSource (a:=a)) :=
  (hB.toFinset.toList.flatMap (fun f=>f.1.realAnchors S P k f.2.1)).toFinset

theorem TypedPairFinitePackets.realRawAnchors_of_fact {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (c : PrintedLocalMatchCell a) (i j : ℕ) (d : PrintedRawPairSource (a:=a))
    (hf : (i,j)∈(B.cell c).graph) (hd : d∈c.realAnchors S P k i) :
    d∈B.realRawAnchors S P k hB := by
  simp only [realRawAnchors,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList,Set.Finite.mem_toFinset]
  exact ⟨⟨c,i,j⟩,hf,hd⟩

theorem TypedPairFinitePackets.realRawAnchors_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (d : PrintedRawPairSource (a:=a)) :
    d∈B.realRawAnchors S P k hB ↔ ∃ c i j,(c,i,j)∈B.facts ∧ d∈c.realAnchors S P k i := by
  simp only [realRawAnchors,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨c,i,j⟩,hf,hd⟩
    exact ⟨c,i,j,hf,hd⟩
  · rintro ⟨c,i,j,hf,hd⟩
    exact ⟨⟨c,i,j⟩,hf,hd⟩

theorem TypedPairFinitePackets.realAnchors_sub_rawAnchors {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) :
    B.realRawAnchors S P k hB ⊆ B.rawAnchors S P k hB := by
  intro d hd
  obtain ⟨c,i,j,hf,hd'⟩ := (B.realRawAnchors_iff S P k hB d).mp hd
  apply B.rawAnchors_of_fact S P k hB c i j d hf
  cases c <;> simp [PrintedLocalMatchCell.realAnchors] at hd' ⊢ <;> first | exact hd' | exact hd'.1

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.realRawAnchors_iff


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace TypedPairFinitePackets
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

/-- The actual inverse in the current packet is a provisional source
index, never used as a donor score or assumed fresh. -/
def prospectiveInverse (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (b : Bool) (J : ℕ) : ℕ :=
  ((B.installedReindex P S k b).perm r).symm J

def prospectiveParent (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (b : Bool) (J : ℕ) :
    (scheduleNode S r).physicalParent :=
  (actualPairRankPosition S P k r b (B.prospectiveInverse P S k r b J)).1

theorem prospectiveInverse_target (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k r : Rank a) (b : Bool) (J : ℕ) :
    (B.installedReindex P S k b).perm r (B.prospectiveInverse P S k r b J)=J :=
  ((B.installedReindex P S k b).perm r).apply_symm_apply J

/-- If a local target digit is occupied, its holder is the literal
inverse of that target under any installed extension. In the
physical cells, the holder is a real raw anchor, not a dummy class
representative. Thus exact active-target cleanliness yields range
freshness for the target digit used by donor dispatch. -/
theorem target_fresh_of_inverse_real (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (hB : B.facts.Finite)
    (A : Finset (PrintedRawPairSource (a:=a)))
    (hClean : ∀ d∈B.realRawAnchors S P k hB,
      d.motionImage (B.installedReindex P S k)∈A)
    (b : Bool) (r : Rank a) (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource (a:=a))∉A)
    (c : PrintedLocalMatchCell a) (i j : ℕ)
    (hPerm : (B.cell c).perm i=j)
    (hReal : (⟨b,r,B.prospectiveInverse P S k r b J⟩ : PrintedRawPairSource (a:=a))∈
      c.realAnchors S P k i) :
    j∉(B.cell c).range := by
  intro hRg
  obtain ⟨⟨i',j'⟩,hE,hj'⟩ := Finset.mem_image.mp hRg
  change j'=j at hj'
  subst j'
  have hi := (B.cell c).perm.injective (((B.cell c).perm_matches hE).trans hPerm.symm)
  subst i'
  have H := hClean _ (B.realRawAnchors_of_fact S P k hB c i j _ hE hReal)
  change (⟨b,r,(B.installedReindex P S k b).perm r
    (B.prospectiveInverse P S k r b J)⟩ : PrintedRawPairSource (a:=a))∈A at H
  rw [B.prospectiveInverse_target] at H
  exact hJ H

theorem prospectiveParent_held
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    (C : PrintedActualChartFiniteState P S k x F W A)
    (b : Bool) (r : Rank a) (J : ℕ)
    (hAnc : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      (⟨b,p.rank.1,p.parent J⟩ : PrintedRawPairSource)∈A) :
    ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      C.packet.stableVertex P S k p.rank.1 b
        ((scheduleNode S r).physicalParentCode (C.packet.prospectiveParent P S k r b J)) (p.parent J) := by
  intro p hp
  let G := C.packet.installedReindex P S k b
  let i := C.packet.prospectiveInverse P S k r b J
  have hs := ((printedDiagramAddressData S).nodeParent r).trans hp
  have he : (scheduleNode S r).physicalParentCode (C.packet.prospectiveParent P S k r b J)=p.parent i :=
    actualPairRankPosition_parent S P k r b p hs i
  rw [he]
  have hPick := C.placed b p.rank.1 (p.parent J) (hAnc p hp)
  have hEq : p.parent i=(F b).perm p.rank.1 (C.pick b p.rank.1 (p.parent J)) := by
    apply (G.perm p.rank.1).injective
    rw [←G.parent r p hs i,show G.perm r i=J from C.packet.prospectiveInverse_target P S k r b J]
    exact (hPick C.packet (fun _=>Finset.Subset.refl _)).symm
  exact hEq.symm ▸ hPick

end TypedPairFinitePackets
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.target_fresh_of_inverse_real
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.prospectiveParent_held

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Literal rows not carrying split or class constraints. In particular
the first rank above the class row is ordinary on sides with no extra
classes. -/
def IsPairedOrdinaryRank {a : Ordinal.{u}} (P : PairWindowSpec) (k r : Rank a) (b : Bool) : Prop :=
  r.1<k.1 ∨ (k.1+1<r.1 ∧ ¬ (r.1=k.1+2 ∧ P.extra b=true))

theorem IsPairedOrdinaryRank.plain {a : Ordinal.{u}} {P : PairWindowSpec} {k r : Rank a} {b : Bool}
    (h : IsPairedOrdinaryRank P k r b) : P.childAt k r b=.plain := by
  rcases h with h|⟨h,hE⟩
  · exact P.childAt_belowSplit k r b h
  · have hr := (lt_add_one k.1).trans h
    unfold PairWindowSpec.childAt
    rw [ite_eq_right hr.ne.symm,ite_eq_right h.ne.symm,ite_eq_right hE]

def pairedOrdinaryCell {a : Ordinal.{u}} (k r : Rank a) (b : Bool) (p : ℕ) :
    PrintedLocalMatchCell a :=
  if r.1<k.1 then .prefixCell r p else .ordinary b r p

def PairWindowSpec.ordinaryDigitRaw {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (b : Bool)
    (h : IsPairedOrdinaryRank P k r b) (i : ℕ) : ℕ :=
  (Equiv.cast (congrArg PairChildSpec.Digit h.plain) :
    (P.childAt k r b).Digit≃PairChildSpec.plain.Digit) (actualPairRankPosition S P k r b i).2

theorem TypedPairFinitePackets.ordinary_legal_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (b : Bool) (h : IsPairedOrdinaryRank P k r b) (i j : ℕ) :
    B.legalLocalGraph P k r b (pairRawParentKey P S k r b i)
      (actualPairRankPosition S P k r b i).2 (actualPairRankPosition S P k r b j).2 ↔
    (P.ordinaryDigitRaw S k r b h i,P.ordinaryDigitRaw S k r b h j)∈
      (B.cell (pairedOrdinaryCell k r b (pairRawParentKey P S k r b i))).graph := by
  unfold legalLocalGraph pairedOrdinaryCell
  rcases h with h|⟨h,hE⟩
  · rw [dite_eq_left h,ite_eq_left h]
    rfl
  · have hr := (lt_add_one k.1).trans h
    have hneq : r≠k := fun e=>hr.ne (congrArg Subtype.val e).symm
    rw [dite_eq_right hr.not_gt,dite_eq_right hneq,dite_eq_right h.ne.symm,dite_eq_right hE,ite_eq_right hr.not_gt]
    rfl

def PairWindowSpec.ordinaryRepresentative {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (b : Bool)
    (h : IsPairedOrdinaryRank P k r b) (p : (scheduleNode S r).physicalParent) (n : ℕ) : ℕ :=
  let e : (P.childAt k r b).Digit≃PairChildSpec.plain.Digit :=
    Equiv.cast (congrArg PairChildSpec.Digit h.plain)
  (actualPairRankPosition S P k r b).symm (p,e.symm n)

theorem PairWindowSpec.ordinaryRepresentative_reads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (b : Bool)
    (h : IsPairedOrdinaryRank P k r b) (p : (scheduleNode S r).physicalParent) (n : ℕ) :
    let i := P.ordinaryRepresentative S k r b h p n
    (actualPairRankPosition S P k r b i).1=p ∧ P.ordinaryDigitRaw S k r b h i=n := by
  dsimp only
  unfold ordinaryRepresentative ordinaryDigitRaw
  rw [Equiv.apply_symm_apply]
  let e : (P.childAt k r b).Digit≃PairChildSpec.plain.Digit :=
    Equiv.cast (congrArg PairChildSpec.Digit h.plain)
  exact ⟨rfl,e.apply_symm_apply _⟩

/-- Transfer a genuinely fresh original corpus donor, avoiding a finite
set computed from the occupied physical cell, into that cell. The
donor's score or path obligations are not weakened in this step. -/
theorem TypedPairFinitePackets.installPairedOrdinaryFromDonor {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (b : Bool)
    (h : IsPairedOrdinaryRank P k r b) (F : RawReindexing (printedDiagramSpec S))
    (p : (scheduleNode S r).physicalParent) (J : ℕ) (Good : ℕ→Prop)
    (hDonor : ∀ U : Finset ℕ, ∃ i∉U, (actualPairRankPosition S P k r b (F.perm r i)).1=p ∧ Good i)
    (hPlaced : ∀ v : ParentSpec r,(scheduleNode S r).parent=some v →
      B.stableVertex P S k v.rank.1 b ((scheduleNode S r).physicalParentCode p) (v.parent J))
    (hTarget : P.ordinaryDigitRaw S k r b h J∉
      (B.cell (pairedOrdinaryCell k r b ((scheduleNode S r).physicalParentCode p))).range) :
    ∃ i, ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ Good i ∧
      C.stableVertex P S k r b (F.perm r i) J := by
  let c := pairedOrdinaryCell k r b ((scheduleNode S r).physicalParentCode p)
  let lift (n : ℕ) := P.ordinaryRepresentative S k r b h p n
  let U := (B.cell c).domain.image (fun n => (F.perm r).symm (lift n))
  obtain ⟨i,hi,hp,hGood⟩ := hDonor U
  let raw := F.perm r i
  let m := P.ordinaryDigitRaw S k r b h raw
  let n := P.ordinaryDigitRaw S k r b h J
  have hRawPar : pairRawParentKey P S k r b raw=(scheduleNode S r).physicalParentCode p :=
    congrArg (scheduleNode S r).physicalParentCode hp
  have hLift := P.ordinaryRepresentative_reads S k r b h p m
  have hRaw : raw=lift m := by
    apply (actualPairRankPosition S P k r b).injective
    apply Prod.ext
    · exact hp.trans hLift.1.symm
    · exact (Equiv.cast (congrArg PairChildSpec.Digit h.plain)).injective hLift.2.symm
  have hm : m∉(B.cell c).domain := by
    intro hm
    have hu : (F.perm r).symm (lift m)∈U := Finset.mem_image_of_mem _ hm
    rw [←hRaw] at hu
    exact hi (by simpa only [raw,Equiv.symm_apply_apply] using hu)
  let C := B.insertFresh c m n hm hTarget
  have hBC : C.Includes B := B.insertFresh_monotone c m n hm hTarget
  refine ⟨i,C,hBC,B.facts_finite_insertFresh hB c m n hm hTarget,hGood,?_⟩
  apply C.stableVertex_of_local P S k r b raw J
  · intro v hv
    have hv' : parentSpec ((printedDiagramSpec S).shape r)=some v :=
      ((printedDiagramAddressData S).nodeParent r).trans hv
    rw [←actualPairRankPosition_parent S P k r b v hv' raw,show (actualPairRankPosition S P k r b raw).1=p from hp]
    exact B.stableVertex_mono C hBC P S k _ b _ _ (hPlaced v hv)
  · apply (C.ordinary_legal_iff P S k r b h raw J).2
    rw [hRawPar]
    exact B.insertFresh_contains c m n hm hTarget

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installPairedOrdinaryFromDonor



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

namespace TypedPairFinitePackets
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem ordinary_target_fresh_of_clean (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (hB : B.facts.Finite)
    (A : Finset (PrintedRawPairSource (a:=a)))
    (hClean : ∀ d∈B.realRawAnchors S P k hB,
      d.motionImage (B.installedReindex P S k)∈A)
    (b : Bool) (r : Rank a) (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource (a:=a))∉A)
    (h : IsPairedOrdinaryRank P k r b) :
    P.ordinaryDigitRaw S k r b h J∉
      (B.cell (pairedOrdinaryCell k r b ((scheduleNode S r).physicalParentCode
        (B.prospectiveParent P S k r b J)))).range := by
  let i := B.prospectiveInverse P S k r b J
  let p := pairRawParentKey P S k r b i
  let c := pairedOrdinaryCell k r b p
  let m := P.ordinaryDigitRaw S k r b h i
  let j := P.ordinaryDigitRaw S k r b h J
  have hCh := B.installedReindex_child P S k r b i
  rw [show (B.installedReindex P S k b).perm r i=J from B.prospectiveInverse_target P S k r b J] at hCh
  change (actualPairRankPosition S P k r b J).2=
    B.childPerm P k r b p (actualPairRankPosition S P k r b i).2 at hCh
  apply B.target_fresh_of_inverse_real P S k hB A hClean b r J hJ c m j
  · rcases h with hb|⟨hb,hE⟩
    · simp only [c,pairedOrdinaryCell,ite_eq_left hb,cell,m,j,PairWindowSpec.ordinaryDigitRaw]
      rw [hCh]
      simp only [childPerm,dite_eq_left hb]
      exact (equiv_apply_conjugate _ _ _).symm
    · have hgt := (lt_add_one k.1).trans hb
      have hneq : r≠k := fun e=>hgt.ne (congrArg Subtype.val e).symm
      simp only [c,pairedOrdinaryCell,ite_eq_right hgt.not_gt,cell,m,j,PairWindowSpec.ordinaryDigitRaw]
      rw [hCh]
      simp only [childPerm,dite_eq_right hgt.not_gt,dite_eq_right hneq,dite_eq_right hb.ne.symm,
        dite_eq_right hE]
      exact (equiv_apply_conjugate _ _ _).symm
  · change (⟨b,r,i⟩ : PrintedRawPairSource (a:=a))∈c.realAnchors S P k m
    rcases h with hb|⟨hb,hE⟩
    · simp only [c,pairedOrdinaryCell,ite_eq_left hb,PrintedLocalMatchCell.realAnchors,
        PrintedLocalMatchCell.rawAnchors,dite_eq_left hb]
      apply List.mem_flatMap.mpr
      refine ⟨b,by cases b <;> simp,?_⟩
      apply (PrintedRawPairSource.atPhysicalChild_mk_iff S P k r b p i _).2
      exact ⟨rfl,(Equiv.symm_apply_apply _ _).symm⟩
    · have hgt := (lt_add_one k.1).trans hb
      have hg : k.1<r.1 ∧ r.1≠k.1+1 ∧ ¬(r.1=k.1+2 ∧ P.extra b=true) :=
        ⟨hgt,hb.ne.symm,hE⟩
      simp only [c,pairedOrdinaryCell,ite_eq_right hgt.not_gt,PrintedLocalMatchCell.realAnchors,
        PrintedLocalMatchCell.rawAnchors,dite_eq_left hg]
      apply (PrintedRawPairSource.atPhysicalChild_mk_iff S P k r b p i _).2
      exact ⟨rfl,(Equiv.symm_apply_apply _ _).symm⟩

theorem sharedSplit_target_fresh_of_clean (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (hB : B.facts.Finite)
    (A : Finset (PrintedRawPairSource (a:=a)))
    (hClean : ∀ d∈B.realRawAnchors S P k hB,
      d.motionImage (B.installedReindex P S k)∈A)
    (b : Bool) (J j : ℕ) (hJ : (⟨b,k,J⟩ : PrintedRawPairSource (a:=a))∉A)
    (h : (P.splitDigitRaw S k b J).1=Sum.inl j) :
    j∉(B.cell (.shared ((scheduleNode S k).physicalParentCode
        (B.prospectiveParent P S k k b J)))).range := by
  let i := B.prospectiveInverse P S k k b J
  let p := pairRawParentKey P S k k b i
  have hs := B.split_read P S k b i
  rw [show (B.installedReindex P S k b).perm k i=J from B.prospectiveInverse_target P S k k b J] at hs
  have hv := congrArg Subtype.val hs
  rw [h] at hv
  cases hType : (P.splitDigitRaw S k b i).1 with
  | inl m =>
    have hPerm : (B.commonSplit p).perm m=j := by
      simp only [typedSplitChildPermutation,Equiv.coe_fn_mk,hType] at hv
      exact (Sum.inl.inj hv).symm
    apply B.target_fresh_of_inverse_real P S k hB A hClean b k J hJ (.shared p) m j hPerm
    change (⟨b,k,i⟩ : PrintedRawPairSource (a:=a))∈(.shared p : PrintedLocalMatchCell a).realAnchors S P k m
    simp only [PrintedLocalMatchCell.realAnchors,PrintedLocalMatchCell.rawAnchors]
    apply List.mem_flatMap.mpr
    refine ⟨b,by cases b <;> simp,?_⟩
    apply (PrintedRawPairSource.atPhysicalChild_mk_iff S P k k b p i _).2
    refine ⟨rfl,(printedChildAtSplit P k b).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hType
  | inr m =>
    simp [typedSplitChildPermutation,hType] at hv

theorem privateSplit_target_fresh_of_clean (B : TypedPairFinitePackets a) (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (hB : B.facts.Finite)
    (A : Finset (PrintedRawPairSource (a:=a)))
    (hClean : ∀ d∈B.realRawAnchors S P k hB,
      d.motionImage (B.installedReindex P S k)∈A)
    (b : Bool) (J j : ℕ) (hJ : (⟨b,k,J⟩ : PrintedRawPairSource (a:=a))∉A)
    (hBv : P.privatePart b=true) (h : (P.splitDigitRaw S k b J).1=Sum.inr j) :
    j∉(B.cell (.privateCell b ((scheduleNode S k).physicalParentCode
        (B.prospectiveParent P S k k b J)))).range := by
  let i := B.prospectiveInverse P S k k b J
  let p := pairRawParentKey P S k k b i
  have hs := B.split_read P S k b i
  rw [show (B.installedReindex P S k b).perm k i=J from B.prospectiveInverse_target P S k k b J] at hs
  have hv := congrArg Subtype.val hs
  rw [h] at hv
  cases hType : (P.splitDigitRaw S k b i).1 with
  | inl m =>
    simp [typedSplitChildPermutation,hType] at hv
  | inr m =>
    have hPerm : (B.privateSplit b p).perm m=j := by
      simp only [typedSplitChildPermutation,Equiv.coe_fn_mk,hType] at hv
      exact (Sum.inr.inj hv).symm
    apply B.target_fresh_of_inverse_real P S k hB A hClean b k J hJ (.privateCell b p) m j hPerm
    change (⟨b,k,i⟩ : PrintedRawPairSource (a:=a))∈(.privateCell b p : PrintedLocalMatchCell a).realAnchors S P k m
    simp only [PrintedLocalMatchCell.realAnchors,PrintedLocalMatchCell.rawAnchors,dite_eq_left hBv]
    apply (PrintedRawPairSource.atPhysicalChild_mk_iff S P k k b p i _).2
    refine ⟨rfl,(printedChildAtSplit P k b).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hType

end TypedPairFinitePackets
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.ordinary_target_fresh_of_clean
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.sharedSplit_target_fresh_of_clean
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.privateSplit_target_fresh_of_clean

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000

namespace PrintedRawPairSource
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem sameOwner_sameSide_eq (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (d e : PrintedRawPairSource (a:=a)) (hs : d.side=e.side)
    (h : d.SameOwner S P k e) : d=e := by
  rcases d with ⟨b,r,i⟩
  rcases e with ⟨c,t,j⟩
  change b=c at hs
  subst c
  obtain ⟨hR,hK⟩ := h
  change r=t at hR
  subst t
  exact congrArg (fun l=>(⟨b,r,l⟩ : PrintedRawPairSource (a:=a)))
    (P.vertexOwner_injectiveOnSide S k r b hK)

theorem sameOwner_refl (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (d : PrintedRawPairSource (a:=a)) : d.SameOwner S P k d := ⟨rfl,rfl⟩

theorem sameOwner_sym (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (d e : PrintedRawPairSource (a:=a)) (h : d.SameOwner S P k e) :
    e.SameOwner S P k d := ⟨h.1.symm,h.2.symm⟩

theorem sameOwner_trans (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (d e g : PrintedRawPairSource (a:=a)) (h : d.SameOwner S P k e)
    (h' : e.SameOwner S P k g) : d.SameOwner S P k g := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem sameOwner_above_eq (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (d e : PrintedRawPairSource (a:=a)) (hr : k.1<d.rank.1)
    (h : d.SameOwner S P k e) : d=e := by
  rcases d with ⟨b,r,i⟩
  rcases e with ⟨c,t,j⟩
  obtain ⟨hR,hK⟩ := h
  change r=t at hR
  subst t
  change k.1<r.1 at hr
  have hn : r≠k := fun h=>hr.ne (congrArg Subtype.val h).symm
  have he : b=c ∧ i=j := by
    simpa [PairWindowSpec.vertexOwner,hr.not_gt,hn] using hK
  rcases he with ⟨rfl,rfl⟩
  rfl

theorem sameOwner_privateSplit_eq (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (b : Bool) (i m : ℕ) (hP : (P.splitDigitRaw S k b i).1=Sum.inr m)
    (e : PrintedRawPairSource (a:=a)) (h : (⟨b,k,i⟩ : PrintedRawPairSource (a:=a)).SameOwner S P k e) :
    (⟨b,k,i⟩ : PrintedRawPairSource (a:=a))=e := by
  rcases e with ⟨c,t,j⟩
  obtain ⟨hR,hK⟩ := h
  change k=t at hR
  subst t
  cases hd : (P.splitDigitRaw S k c j).1 with
  | inl n => simp [PairWindowSpec.vertexOwner,hP,hd] at hK
  | inr n =>
    have he : b=c ∧ i=j := by simpa [PairWindowSpec.vertexOwner,hP,hd] using hK
    rcases he with ⟨rfl,rfl⟩
    rfl

theorem sharedSplit_sameOwner_data (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (b c : Bool) (i j m : ℕ)
    (h : (P.splitDigitRaw S k b i).1=Sum.inl m)
    (he : P.vertexOwner S k k b i=P.vertexOwner S k k c j) :
    (P.splitDigitRaw S k c j).1=Sum.inl m ∧
      (actualPairRankPosition S P k k b i).1=(actualPairRankPosition S P k k c j).1 := by
  cases hh : (P.splitDigitRaw S k c j).1 with
  | inl l =>
    have hv : pairRawParentKey P S k k b i=pairRawParentKey P S k k c j ∧ m=l := by
      simpa [PairWindowSpec.vertexOwner,h,hh,pairRawParentKey] using he
    exact ⟨congrArg Sum.inl hv.2.symm,(scheduleNode S k).physicalParentCode.injective hv.1⟩
  | inr l => simp [PairWindowSpec.vertexOwner,h,hh] at he

theorem prefix_owner_both (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k r : Rank a) (b c : Bool) (i : ℕ) (hr : r.1<k.1) :
    (⟨b,r,i⟩ : PrintedRawPairSource (a:=a)).SameOwner S P k ⟨c,r,i⟩ := by
  exact ⟨rfl,by simp [PairWindowSpec.vertexOwner,hr]⟩

end PrintedRawPairSource

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem vertex_fiber_single (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈T.R)
    (h : ∀ e,d.SameOwner S P k e→d=e) :
    T.R.filter (fun e=>d.SameOwner S P k e)={d} := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_singleton]
  refine ⟨fun he=>(h e he.2).symm,?_⟩
  intro hE
  subst e
  exact ⟨hd,PrintedRawPairSource.sameOwner_refl S P k d⟩

theorem vertex_fiber_both (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈T.R)
    (r : Rank a) (J : Bool→ℕ)
    (hJ : ∀ b,d.SameOwner S P k (⟨b,r,J b⟩ : PrintedRawPairSource (a:=a))) :
    T.R.filter (fun e=>d.SameOwner S P k e)={⟨false,r,J false⟩,⟨true,r,J true⟩} := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨_,he⟩
    have E : e = (⟨e.side,r,J e.side⟩ : PrintedRawPairSource (a:=a)) :=
      PrintedRawPairSource.sameOwner_sameSide_eq S P k _ _ rfl
        (PrintedRawPairSource.sameOwner_trans S P k _ _ _
          (PrintedRawPairSource.sameOwner_sym S P k _ _ he) (hJ e.side))
    cases hb : e.side
    · exact Or.inl (hb ▸ E)
    · exact Or.inr (hb ▸ E)
  · rintro (rfl|rfl)
    · exact ⟨T.ownerClosed d hd _ (hJ false),hJ false⟩
    · exact ⟨T.ownerClosed d hd _ (hJ true),hJ true⟩

theorem owner_fiber_fresh (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : ℕ) (d e : PrintedRawPairSource (a:=a)) (hd : d∉T.active n)
    (he : d.SameOwner S P k e) : e∉T.active n := by
  intro he'
  exact hd ((T.active_closed n).1 e he' d (PrintedRawPairSource.sameOwner_sym S P k _ _ he))

theorem vertex_active_parent (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (d : PrintedRawPairSource (a:=a)) (hd : d∈T.R)
    (hRank : d.rank=(T.order.get n).rank) :
    ∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈T.active n.1 := by
  intro p hp
  exact T.active_of_earlier_rank _ (T.parentClosed d hd p hp) n
    (p.rank.2.trans_le (congrArg Subtype.val hRank).le)

theorem sharedSplit_commonParents (T : PrintedPairedChronologicalBlueprint S P k x B U)
    {n : ℕ} (C : T.Stage n) (gap : PrintedWidthTwo (L:=L) a) (J : Bool→ℕ)
    (hJ : ∀ b,P.splitCommonRaw S k b (J b))
    (hOwner : P.vertexOwner S k k false (J false)=P.vertexOwner S k k true (J true)) :
    ∀ b,C.packet.prospectiveParent P S k k b (J b)=
      C.packet.prospectiveParent P S k k false (J false) := by
  let M := C.packet.installedMotion P S gap k
  let i (b : Bool) := C.packet.prospectiveInverse P S k k b (J b)
  have ht (b : Bool) : (M.side b).perm k (i b)=J b :=
    C.packet.prospectiveInverse_target P S k k b (J b)
  have hr := (M.vertex k false true (i false) (i true)).mp (by rwa [ht false,ht true])
  have hc := (M.split false (i false)).mp (ht false ▸ hJ false)
  obtain ⟨j,hj⟩ := hc
  have e := (PrintedRawPairSource.sharedSplit_sameOwner_data S P k false true _ _ j hj hr).2
  intro b
  cases b
  · rfl
  · exact e.symm

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.vertex_fiber_both
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.sharedSplit_commonParents

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem old_or_fresh_single {b : Bool} {r : Rank a} {J : ℕ}
    (e : PrintedRawPairSource (a:=a)) (he : e∈A∪{⟨b,r,J⟩}) :
    e∈A ∨ e=⟨b,r,J⟩ := (Finset.mem_union.mp he).imp_right Finset.mem_singleton.mp

/-- The general single-incarnation stage processes all literal raw
observations once. Already installed path heads have their requested
rungs frozen before this part of the processing. -/
def addSinglePhysicalVertex (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S))
    (hZ : ∀ b R,R∈W b→R.targetHolds (z b))
    (b : Bool) (r : Rank a)
    (J i : ℕ) (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (G : TypedPairFinitePackets a) (hGB : G.Includes B.packet) (hGF : G.facts.Finite)
    (hPlaced : G.stableVertex P S k r b ((F b).perm r i) J)
    (base : ∀ hr l n v,(PrintedRawFiniteRead.base r hr l J n v : PrintedRawFiniteRead L S)∈W b →
      occurrenceReadRaw P S k x (.base b r hr i) n=v)
    (path : ∀ hr l n u m,(PrintedRawFiniteRead.path r hr l J n u m : PrintedRawFiniteRead L S)∈W b →
      (⟨b,(scheduleLadder L r hr n).1,m⟩ : PrintedRawPairSource)∈A →
      prefixRead n (S.words r n) (occurrenceReadRaw P S k x (.path b r hr i))=
        B.pick b (scheduleLadder L r hr n).1 m)
    (lower : ∀ (q : Rank a) (hr : q.1+1=r.1),∀ p∈B.lowerPorts z b q r hr J,
      occurrenceReadRaw P S k x (.bit b q r hr i p.1)=p.2)
    (upper : ∀ (t : Rank a) (ht : r.1+1=t.1),∀ p∈B.upperPorts z b r t ht J,
      occurrenceReadRaw P S k x (.bit b r t ht p.1 i)=p.2) :
    PrintedActualChartFiniteState P S k x F W (A∪{⟨b,r,J⟩}) := by
  let d₀ : PrintedRawPairSource := ⟨b,r,J⟩
  let p : Bool→Rank a→ℕ→ℕ := fun c u j=>
    if (⟨c,u,j⟩ : PrintedRawPairSource)=d₀ then i else B.pick c u j
  have pOld (c : Bool) (u : Rank a) (j : ℕ) (hm : (⟨c,u,j⟩ : PrintedRawPairSource)∈A) :
      p c u j=B.pick c u j := by
    apply ite_eq_right
    intro he
    apply hFresh
    change d₀∈A
    rw [←he]
    exact hm
  have pNew : p b r J=i := ite_eq_left rfl
  apply B.extendWithNewChecks G hGB hGF p
  · intro c u j hj
    rcases old_or_fresh_single _ hj with hj|he
    · rw [pOld c u j hj]
      exact B.packet.stableVertex_mono G hGB P S k u c _ _ (B.placed c u j hj)
    · obtain ⟨ec,eu,ej⟩ := PrintedRawPairSource.mk.inj he
      subst c u j
      simpa only [pNew] using hPlaced
  · intro c R hR hReady hNot
    cases R with
    | base u hu l j n v =>
      have h := hReady (u,j) (by simp [PrintedRawFiniteRead.targetSlots])
      rcases old_or_fresh_single (⟨c,u,j⟩ : PrintedRawPairSource) h with hj|he
      · exact (hNot (by simpa [PrintedRawFiniteRead.targetSlots] using hj)).elim
      · obtain ⟨ec,eu,ej⟩ := PrintedRawPairSource.mk.inj he
        subst c u j
        change occurrenceReadRaw P S k x (.base b r hu (p b r J)) n=v
        rw [pNew]
        exact base hu l n v hR
    | path d hd l j n u m =>
      have h := hReady (d,j) (by simp [PrintedRawFiniteRead.targetSlots])
      rcases old_or_fresh_single (⟨c,d,j⟩ : PrintedRawPairSource) h with hj|he
      · have hm := hOldPaths c d hd l j n u m hR hj
        apply (hNot ?_).elim
        intro v hv
        rcases List.mem_cons.mp hv with rfl|hm'
        on_goal 2 => obtain rfl := List.mem_singleton.mp hm'
        · exact hj
        · exact hm
      · obtain ⟨ec,ed,ej⟩ := PrintedRawPairSource.mk.inj he
        subst c d j
        let u' := (scheduleLadder L r hd n).1
        have hm := old_or_fresh_single (⟨b,u',m⟩ : PrintedRawPairSource)
          (hReady (u',m) (by simp [PrintedRawFiniteRead.targetSlots,u']))
        have h := hm.resolve_right (fun e=> (scheduleLadder L r hd n).2.ne
          (congrArg (fun v : PrintedRawPairSource=>v.rank.1) e))
        change prefixRead n (S.words r n) (occurrenceReadRaw P S k x (.path b r hd (p b r J)))=
          p b u' m
        rw [pNew,pOld b u' m h]
        exact path hd l n u m hR h
    | bit v u h l j n m f =>
      have hJ := old_or_fresh_single (⟨c,u,j⟩ : PrintedRawPairSource) (hReady (u,j) (by simp [PrintedRawFiniteRead.targetSlots]))
      have hM := old_or_fresh_single (⟨c,v,m⟩ : PrintedRawPairSource) (hReady (v,m) (by simp [PrintedRawFiniteRead.targetSlots]))
      rcases hJ with hJ|eJ
      · rcases hM with hM|eM
        · apply (hNot ?_).elim
          intro d hd
          rcases List.mem_cons.mp hd with rfl|hm'
          · exact hJ
          · obtain rfl := List.mem_singleton.mp hm'
            exact hM
        · obtain ⟨ec,ev,em⟩ := PrintedRawPairSource.mk.inj eM
          subst c v m
          have hWant : occurrenceReadRaw P S k z (.bit b r u h j J)=f := hZ b _ hR
          have hScore := upper u h _ (B.upperPorts_mem z b r u h J j hJ)
          change occurrenceReadRaw P S k x (.bit b r u h (p b u j) (p b r J))=f
          rw [pNew,pOld b u j hJ]
          exact hScore.trans hWant
      · obtain ⟨ec,eu,ej⟩ := PrintedRawPairSource.mk.inj eJ
        subst c u j
        rcases hM with hM|eM
        · have hWant : occurrenceReadRaw P S k z (.bit b v r h J m)=f := hZ b _ hR
          have hScore := lower v h _ (B.lowerPorts_mem z b v r h J m hM)
          change occurrenceReadRaw P S k x (.bit b v r h (p b r J) (p b v m))=f
          rw [pNew,pOld b v m hM]
          exact hScore.trans hWant
        · obtain ⟨_,e,_⟩ := PrintedRawPairSource.mk.inj eM
          exact ((lt_add_one v.1).ne ((h.trans (congrArg Subtype.val e).symm).symm)).elim

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.addSinglePhysicalVertex

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedActualInitialPath {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (F : RawReindexing (printedDiagramSpec S)) (v : ℕ→ℕ) (d : ℕ) : List ℕ :=
  List.ofFn fun i : Fin d=>
    (F.paths r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)).symm v i.1

theorem printedActualInitialPath_length {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (F : RawReindexing (printedDiagramSpec S)) (v : ℕ→ℕ) (d : ℕ) :
    (printedActualInitialPath S r hr F v d).length=d := by simp [printedActualInitialPath]

theorem printedActualInitialPath_reads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (F : RawReindexing (printedDiagramSpec S)) (v : ℕ→ℕ) (d : ℕ)
    (n : Fin (printedActualInitialPath S r hr F v d).length) :
    F.perm (scheduleLadder L r hr n.1).1
        (renderedFinitePrefixNode (printedActualInitialPath S r hr F v d) n (S.words r))=
      prefixRead n.1 (S.words r n.1) v := by
  let H := F.paths r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)
  have e : renderedFinitePrefixNode (printedActualInitialPath S r hr F v d) n (S.words r)=
      prefixRead n.1 (S.words r n.1) (H.symm v) := by
    unfold renderedFinitePrefixNode prefixRead
    apply congrArg (S.words r n.1)
    funext i
    simp only [printedActualInitialPath,List.getElem_ofFn]
    rfl
  rw [e,←F.path r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)]
  change prefixRead n.1 (S.words r n.1) (H (H.symm v))=_
  rw [Homeomorph.apply_symm_apply]


end
end InvariantsUniversality.Chapter4.Interval



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- When the target rung has already been matched, inverse-reading an
arbitrary target prefix selects that very original source rung. There
is no consistency choice left between different depths. -/
theorem TypedPairFinitePackets.originalInitialPath_stableRung {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : IsSuccLimit r.1)
    (B : TypedPairFinitePackets a) (b : Bool) (F : RawReindexing (printedDiagramSpec S))
    (v : ℕ→ℕ) (d n : ℕ) (hn : n<d)
    (hKnown : ∃ m,B.stableVertex P S k (scheduleLadder L r hr n).1 b m
      (prefixRead n (S.words r n) v)) :
    let M := F.after (B.installedReindex P S k b)
    let old := printedActualInitialPath S r hr M v d
    let N := renderedFinitePrefixNode old ⟨n,(printedActualInitialPath_length S r hr M v d).symm ▸ hn⟩ (S.words r)
    B.stableVertex P S k (scheduleLadder L r hr n).1 b
      (F.perm (scheduleLadder L r hr n).1 N) (prefixRead n (S.words r n) v) := by
  let M := F.after (B.installedReindex P S k b)
  let old := printedActualInitialPath S r hr M v d
  let h' : n<old.length := (printedActualInitialPath_length S r hr M v d).symm ▸ hn
  let N := renderedFinitePrefixNode old ⟨n,h'⟩ (S.words r)
  let t := (scheduleLadder L r hr n).1
  obtain ⟨m,hm⟩ := hKnown
  have hX := printedActualInitialPath_reads S r hr M v d ⟨n,h'⟩
  have E : (B.installedReindex P S k b).perm t (F.perm t N)=
      (B.installedReindex P S k b).perm t m :=
    hX.trans ((hm B (fun _ => Finset.Subset.refl _)).symm)
  have hEq := ((B.installedReindex P S k b).perm t).injective E
  change B.stableVertex P S k t b (F.perm t N) (prefixRead n (S.words r n) v)
  rw [hEq]
  exact hm

theorem printedOriginalPathRequest_of_prefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (old : List ℕ) (i j : ℕ)
    (hOld : ∀ n (hn : n<old.length),
      (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (x r i):ℕ→ℕ) n=old[n]'hn)
    (n : ℕ) (hn : n<old.length) (m : ℕ) :
    (PrintedRawFiniteRead.path (L:=L) (S:=S) r hr i j n
      (renderedFinitePrefixNode old ⟨n,hn⟩ (S.words r)) m).sourceHolds x := by
  let P : PairWindowSpec := printedRawReaderSpec
  let e := scheduleShape_limit S r hr
  change prefixRead n (S.words r n)
      (occurrenceReadRaw P S r (fun _=>x) (.path false r hr i))=
    renderedFinitePrefixNode old ⟨n,hn⟩ (S.words r)
  rw [occurrenceReadRaw_path P S r _ false r hr _ _ _ e]
  unfold prefixRead renderedFinitePrefixNode
  apply congrArg (S.words r n)
  funext p
  exact hOld p.1 (p.2.trans_le (Nat.succ_le_of_lt hn))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.originalInitialPath_stableRung
#print axioms InvariantsUniversality.Chapter4.Interval.printedOriginalPathRequest_of_prefix

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

theorem TypedPairFinitePackets.installPrivateSplitDemand {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hf : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s : Bool) (i j m n : ℕ)
    (hParent : ∀ p : ParentSpec k,(scheduleNode S k).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent i) (p.parent j))
    (hX : (P.splitDigitRaw S k s i).1=Sum.inr m)
    (hY : (P.splitDigitRaw S k s j).1=Sum.inr n)
    (hFresh : let c : PrintedLocalMatchCell a := .privateCell s (pairRawParentKey P S k k s i)
      m∉(B.cell c).domain ∧ n∉(B.cell c).range) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ C.stableVertex P S k k s i j := by
  let c : PrintedLocalMatchCell a := .privateCell s (pairRawParentKey P S k k s i)
  let C := B.insertFresh c m n hFresh.1 hFresh.2
  have hBC : C.Includes B := B.insertFresh_monotone _ _ _ hFresh.1 hFresh.2
  have hCF : C.facts.Finite := B.facts_finite_insertFresh hf _ _ _ hFresh.1 hFresh.2
  have hC : (m,n)∈(C.cell c).graph := B.insertFresh_contains _ _ _ hFresh.1 hFresh.2
  refine ⟨C,hBC,hCF,C.stableVertex_of_local P S k _ _ _ _ ?_ ?_⟩
  · exact fun p h=>B.stableVertex_mono C hBC P S k _ s _ _ (hParent p h)
  · unfold legalLocalGraph
    rw [dite_eq_right (lt_irrefl _),dite_eq_left rfl]
    change finiteTypedSplitGraph (C.commonSplit _) (C.privateSplit _ _)
      (P.splitDigitRaw S k s i) (P.splitDigitRaw S k s j)
    unfold finiteTypedSplitGraph
    rw [hX,hY]
    exact hC

/-- The two representations of one common split vertex are placed by
one shared fact. Its ordinary member axes cannot get a different
match during a later extension. -/
theorem TypedPairFinitePackets.installCommonSplitDemand {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hf : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (i j : Bool→ℕ) (m n : ℕ) (key : ℕ)
    (hParent : ∀ s, ∀ p : ParentSpec k,(scheduleNode S k).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent (i s)) (p.parent (j s)))
    (hKey : ∀ s,pairRawParentKey P S k k s (i s)=key)
    (hX : ∀ s,(P.splitDigitRaw S k s (i s)).1=Sum.inl m)
    (hY : ∀ s,(P.splitDigitRaw S k s (j s)).1=Sum.inl n)
    (hFresh : let c : PrintedLocalMatchCell a := .shared key
      m∉(B.cell c).domain ∧ n∉(B.cell c).range) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ ∀ s,C.stableVertex P S k k s (i s) (j s) := by
  let c : PrintedLocalMatchCell a := .shared key
  let C := B.insertFresh c m n hFresh.1 hFresh.2
  have hBC : C.Includes B := B.insertFresh_monotone _ _ _ hFresh.1 hFresh.2
  have hCF : C.facts.Finite := B.facts_finite_insertFresh hf _ _ _ hFresh.1 hFresh.2
  have hC : (m,n)∈(C.cell c).graph := B.insertFresh_contains _ _ _ hFresh.1 hFresh.2
  refine ⟨C,hBC,hCF,fun s=>C.stableVertex_of_local P S k _ _ _ _ ?_ ?_⟩
  · exact fun p h=>B.stableVertex_mono C hBC P S k _ s _ _ (hParent s p h)
  · unfold legalLocalGraph
    rw [dite_eq_right (lt_irrefl _),dite_eq_left rfl]
    change finiteTypedSplitGraph (C.commonSplit (pairRawParentKey P S k k s (i s))) (C.privateSplit _ _)
      (P.splitDigitRaw S k s (i s)) (P.splitDigitRaw S k s (j s))
    unfold finiteTypedSplitGraph
    rw [hX s,hY s,hKey s]
    exact hC

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installPrivateSplitDemand
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installCommonSplitDemand

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000


def PairWindowSpec.splitRepresentative {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (b : Bool)
    (p : (scheduleNode S k).physicalParent) (d : SplitChildDigit (P.privatePart b)) : ℕ :=
  let h : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  let e : (P.childAt k k b).Digit≃SplitChildDigit (P.privatePart b) :=
    Equiv.cast (congrArg PairChildSpec.Digit h)
  (actualPairRankPosition S P k k b).symm (p,e.symm d)

theorem PairWindowSpec.splitRepresentative_reads {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (b : Bool)
    (p : (scheduleNode S k).physicalParent) (d : SplitChildDigit (P.privatePart b)) :
    let i := P.splitRepresentative S k b p d
    (actualPairRankPosition S P k k b i).1=p ∧ P.splitDigitRaw S k b i=d := by
  dsimp only
  unfold splitRepresentative splitDigitRaw
  rw [Equiv.apply_symm_apply]
  let h : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  let e : (P.childAt k k b).Digit≃SplitChildDigit (P.privatePart b) :=
    Equiv.cast (congrArg PairChildSpec.Digit h)
  exact ⟨rfl,e.apply_symm_apply _⟩

theorem PairWindowSpec.splitCrossOwner_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (b c : Bool) (hbc : b≠c)
    (i j : ℕ) :
    P.vertexOwner S k k b i=P.vertexOwner S k k c j ↔
      (∀ n,(P.splitDigitRaw S k b i).1=Sum.inl n→(P.splitDigitRaw S k c j).1=Sum.inl n) ∧
      (∃ n,(P.splitDigitRaw S k b i).1=Sum.inl n) ∧
      pairRawParentKey P S k k b i=pairRawParentKey P S k k c j := by
  unfold vertexOwner pairRawParentKey
  rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  cases hx : (P.splitDigitRaw S k b i).1 <;> cases hy : (P.splitDigitRaw S k c j).1
  · constructor
    · intro hh
      obtain ⟨hP,hj⟩ := PrintedVertexOwner.sharedSplit.inj hh
      exact ⟨fun n hn=>congrArg Sum.inl (hj.symm.trans (Sum.inl.inj hn)),⟨_,rfl⟩,hP⟩
    · rintro ⟨hV,_,hP⟩
      exact congrArg₂ PrintedVertexOwner.sharedSplit hP ((Sum.inl.inj (hV _ rfl)).symm)
  · simp
  · simp
  · constructor
    · intro h
      exact (hbc (PrintedVertexOwner.side.inj h).1).elim
    · simp

theorem PairWindowSpec.splitRaw_private_of_noMate {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (b : Bool)
    (i : ℕ)
    (h : ∀ j, (actualPairRankPosition S P k k (!b) j).1=
      (actualPairRankPosition S P k k b i).1 →
      P.vertexOwner S k k b i≠P.vertexOwner S k k (!b) j) :
    ∃ n,(P.splitDigitRaw S k b i).1=Sum.inr n := by
  have hbc : b≠(!b) := by cases b <;> decide
  cases hx : (P.splitDigitRaw S k b i).1 with
  | inr n => exact ⟨n,rfl⟩
  | inl n =>
    let p := (actualPairRankPosition S P k k b i).1
    let t : SplitChildDigit (P.privatePart (!b)) := ⟨Sum.inl n,trivial⟩
    let j := P.splitRepresentative S k (!b) p t
    obtain ⟨hP,hD⟩ := P.splitRepresentative_reads S k (!b) p t
    exfalso
    apply h j hP
    apply (P.splitCrossOwner_iff S k b (!b) hbc i j).2
    refine ⟨?_,⟨n,hx⟩,?_⟩
    · intro m hm
      have he := Sum.inl.inj (hx.symm.trans hm)
      exact (congrArg Subtype.val hD).trans (congrArg Sum.inl he)
    · exact (congrArg (scheduleNode S k).physicalParentCode hP).symm

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

/-- A private donor is selected outside the finitely occupied literal
slots. The owner atlas, not a separate choice of enumeration, forces
the donor into the desired private digit. -/
theorem TypedPairFinitePackets.installActualPrivateSplitFromDonor {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (b : Bool)
    (hPrivate : P.privatePart b=true)
    (F : RawReindexing (printedDiagramSpec S))
    (p : (scheduleNode S k).physicalParent) (J n : ℕ) (Good : ℕ→Prop)
    (hDonor : ∀ U : Finset ℕ, ∃ i∉U, (actualPairRankPosition S P k k b (F.perm k i)).1=p ∧ Good i)
    (hNoMate : ∀ i,Good i→∀ j,
      (actualPairRankPosition S P k k (!b) j).1=(actualPairRankPosition S P k k b (F.perm k i)).1 →
      P.vertexOwner S k k b (F.perm k i)≠P.vertexOwner S k k (!b) j)
    (hPlaced : ∀ v : ParentSpec k,(scheduleNode S k).parent=some v →
      B.stableVertex P S k v.rank.1 b ((scheduleNode S k).physicalParentCode p) (v.parent J))
    (hJ : (P.splitDigitRaw S k b J).1=Sum.inr n)
    (hTarget : n∉(B.cell (.privateCell b ((scheduleNode S k).physicalParentCode p))).range) :
    ∃ i, ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ Good i ∧
      C.stableVertex P S k k b (F.perm k i) J := by
  let key := (scheduleNode S k).physicalParentCode p
  let c : PrintedLocalMatchCell a := .privateCell b key
  let td (n : ℕ) : SplitChildDigit (P.privatePart b) := ⟨Sum.inr n,hPrivate⟩
  let lift (n : ℕ) := P.splitRepresentative S k b p (td n)
  let U := (B.cell c).domain.image (fun n=>(F.perm k).symm (lift n))
  obtain ⟨i,hi,hp,hGood⟩ := hDonor U
  let raw := F.perm k i
  obtain ⟨m,hm⟩ := P.splitRaw_private_of_noMate S k b raw (hNoMate i hGood)
  have hRawPar : pairRawParentKey P S k k b raw=key :=
    congrArg (scheduleNode S k).physicalParentCode hp
  have hLift := P.splitRepresentative_reads S k b p (td m)
  have hRaw : raw=lift m := by
    apply (actualPairRankPosition S P k k b).injective
    apply Prod.ext
    · exact hp.trans hLift.1.symm
    · have hh : P.splitDigitRaw S k b raw=P.splitDigitRaw S k b (lift m) :=
        (Subtype.ext hm : P.splitDigitRaw S k b raw=td m).trans hLift.2.symm
      have h : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
      exact (Equiv.cast (congrArg PairChildSpec.Digit h)).injective hh
  have hFresh : m∉(B.cell c).domain := by
    intro hv
    have hu : (F.perm k).symm (lift m)∈U := Finset.mem_image_of_mem _ hv
    rw [←hRaw] at hu
    exact hi (by simpa only [raw,Equiv.symm_apply_apply] using hu)
  have hPC : ∀ v : ParentSpec k,(scheduleNode S k).parent=some v →
      B.stableVertex P S k v.rank.1 b (v.parent raw) (v.parent J) := by
    intro v hv
    have hh : parentSpec ((printedDiagramSpec S).shape k)=some v :=
      ((printedDiagramAddressData S).nodeParent k).trans hv
    rw [←actualPairRankPosition_parent S P k k b v hh raw,
      show (actualPairRankPosition S P k k b raw).1=p from hp]
    exact hPlaced v hv
  obtain ⟨C,hC,hCF,hStable⟩ :=
    B.installPrivateSplitDemand hB P S k b raw J m n hPC hm hJ
      ⟨by rw [hRawPar];exact hFresh,by rw [hRawPar];exact hTarget⟩
  exact ⟨i,C,hC,hCF,hGood,hStable⟩

/-- Two genuine common donors install the one physical common packet
fact; a representative need only avoid occupied numbers on the left,
because owner equality gives the identical digit on the right. -/
theorem TypedPairFinitePackets.installActualCommonSplitFromDonor {L : LadderSystem.{u}}
    {a : Ordinal.{u}} (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (p : (scheduleNode S k).physicalParent) (J : Bool→ℕ) (n : ℕ) (Good : (Bool→ℕ)→Prop)
    (hDonor : ∀ U : Finset ℕ, ∃ i : Bool→ℕ, i false∉U ∧ Good i ∧
      (∀ s,(actualPairRankPosition S P k k s ((F s).perm k (i s))).1=p) ∧
      P.vertexOwner S k k false ((F false).perm k (i false))=
        P.vertexOwner S k k true ((F true).perm k (i true)))
    (hPlaced : ∀ s, ∀ v : ParentSpec k,(scheduleNode S k).parent=some v →
      B.stableVertex P S k v.rank.1 s ((scheduleNode S k).physicalParentCode p) (v.parent (J s)))
    (hJ : ∀ s,(P.splitDigitRaw S k s (J s)).1=Sum.inl n)
    (hTarget : n∉(B.cell (.shared ((scheduleNode S k).physicalParentCode p))).range) :
    ∃ i, ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ Good i ∧
      ∀ s,C.stableVertex P S k k s ((F s).perm k (i s)) (J s) := by
  let key := (scheduleNode S k).physicalParentCode p
  let c : PrintedLocalMatchCell a := .shared key
  let td (m : ℕ) : SplitChildDigit (P.privatePart false) := ⟨Sum.inl m,trivial⟩
  let lift (m : ℕ) := P.splitRepresentative S k false p (td m)
  let U := (B.cell c).domain.image (fun m=>((F false).perm k).symm (lift m))
  obtain ⟨i,hi,hGood,hp,hEq⟩ := hDonor U
  let raw := fun s=>(F s).perm k (i s)
  obtain ⟨hMate,⟨m,hm⟩,_⟩ := (P.splitCrossOwner_iff S k false true (by decide) (raw false) (raw true)).1 hEq
  have hD : ∀ s, (P.splitDigitRaw S k s (raw s)).1=Sum.inl m := by
    intro s
    cases s with
    | false => exact hm
    | true => exact hMate m hm
  have hKey : ∀ s,pairRawParentKey P S k k s (raw s)=key :=
    fun s=>congrArg (scheduleNode S k).physicalParentCode (hp s)
  have hLift := P.splitRepresentative_reads S k false p (td m)
  have hRaw : raw false=lift m := by
    apply (actualPairRankPosition S P k k false).injective
    apply Prod.ext
    · exact (hp false).trans hLift.1.symm
    · have hh : P.splitDigitRaw S k false (raw false)=P.splitDigitRaw S k false (lift m) :=
        (Subtype.ext hm : P.splitDigitRaw S k false (raw false)=td m).trans hLift.2.symm
      have h : P.childAt k k false=.split (P.privatePart false) := by simp [PairWindowSpec.childAt]
      exact (Equiv.cast (congrArg PairChildSpec.Digit h)).injective hh
  have hFresh : m∉(B.cell c).domain := by
    intro hv
    have hu : ((F false).perm k).symm (lift m)∈U := Finset.mem_image_of_mem _ hv
    rw [←hRaw] at hu
    exact hi (by simpa only [raw,Equiv.symm_apply_apply] using hu)
  have hPC : ∀ s, ∀ v : ParentSpec k,(scheduleNode S k).parent=some v →
      B.stableVertex P S k v.rank.1 s (v.parent (raw s)) (v.parent (J s)) := by
    intro s v hv
    have hh : parentSpec ((printedDiagramSpec S).shape k)=some v :=
      ((printedDiagramAddressData S).nodeParent k).trans hv
    rw [←actualPairRankPosition_parent S P k k s v hh (raw s)]
    rw [show (actualPairRankPosition S P k k s (raw s)).1=p from hp s]
    exact hPlaced s v hv
  obtain ⟨C,hC,hCF,hStable⟩ :=
    B.installCommonSplitDemand hB P S k raw J m n key hPC hKey hD hJ ⟨hFresh,hTarget⟩
  exact ⟨i,C,hC,hCF,hGood,hStable⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installActualPrivateSplitFromDonor
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installActualCommonSplitFromDonor

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

/-- The two realizations of a common owner are one atomic action.
After its genuinely common donor is chosen, no additional cross-side
raw-score hypothesis is needed to combine the two checked records:
each primitive test reads only one side. -/
def joinSides (r : Rank a) (J : Bool→ℕ)
    (side : ∀ b,PrintedActualChartFiniteState P S k x F W (A∪{⟨b,r,J b⟩}))
    (G : TypedPairFinitePackets a) (hGF : G.facts.Finite)
    (hG : ∀ b,G.Includes (side b).packet) :
    PrintedActualChartFiniteState P S k x F W
      (A ∪ ({⟨false,r,J false⟩,⟨true,r,J true⟩} : Finset (PrintedRawPairSource (a:=a)))) := by
  have hSide (b : Bool) (s : Rank a) (j : ℕ)
      (hm : (⟨b,s,j⟩ : PrintedRawPairSource)∈ A∪{⟨false,r,J false⟩,⟨true,r,J true⟩}) :
      (⟨b,s,j⟩ : PrintedRawPairSource)∈ A∪{⟨b,r,J b⟩} := by
    rcases Finset.mem_union.mp hm with h|h
    · exact Finset.mem_union.mpr (Or.inl h)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h
      · have hb : b=false := congrArg PrintedRawPairSource.side h
        subst b
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr h))
      · have hb : b=true := congrArg PrintedRawPairSource.side h
        subst b
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr h))
  refine ⟨G,hGF,(fun b=>(side b).pick b),?_,?_⟩
  · intro b s j hj
    exact (side b).packet.stableVertex_mono G (hG b) P S k s b _ _
      ((side b).placed b s j (hSide b s j hj))
  · intro b Q hQ hReady
    exact (side b).scores b Q hQ (fun v hv=>hSide b v.1 v.2 (hReady v hv))

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.joinSides

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PairWindowSpec.privateSplit_no_cross_owner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (b : Bool)
    (i j n : ℕ) (h : (P.splitDigitRaw S k b i).1=Sum.inr n) :
    P.vertexOwner S k k b i≠P.vertexOwner S k k (!b) j := by
  have hb : b≠ !b := by cases b <;> decide
  cases h' : (P.splitDigitRaw S k (!b) j).1 <;> simp [PairWindowSpec.vertexOwner,h,h',hb]

/-- Exact score vector for one physical slot, across bottom,
successor and limit shapes. The four clauses are precisely those
read by a newly completed source atom. -/
structure PrintedSingleRawPortScores {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (r : Rank a) (J i : ℕ) : Prop where
  base : ∀ hr l n v,(PrintedRawFiniteRead.base r hr l J n v : PrintedRawFiniteRead L S)∈W b →
    occurrenceReadRaw P S k x (.base b r hr i) n=v
  path : ∀ hr l n u m,(PrintedRawFiniteRead.path r hr l J n u m : PrintedRawFiniteRead L S)∈W b →
    (⟨b,(scheduleLadder L r hr n).1,m⟩ : PrintedRawPairSource)∈A →
    prefixRead n (S.words r n) (occurrenceReadRaw P S k x (.path b r hr i))=
      B.pick b (scheduleLadder L r hr n).1 m
  lower : ∀ (q : Rank a) (hr : q.1+1=r.1),∀ p∈B.lowerPorts z b q r hr J,
    occurrenceReadRaw P S k x (.bit b q r hr i p.1)=p.2
  upper : ∀ (t : Rank a) (ht : r.1+1=t.1),∀ p∈B.upperPorts z b r t ht J,
    occurrenceReadRaw P S k x (.bit b r t ht p.1 i)=p.2

theorem printedDispatchPrivateSplit_of_scores {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (hb : P.privatePart b=true)
    (w : (scheduleNode S k).physicalParent) (J j : ℕ)
    (hFresh : (⟨b,k,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec k,(scheduleNode S k).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S k).physicalParentCode w) (p.parent J))
    (hJ : (P.splitDigitRaw S k b J).1=Sum.inr j)
    (hTarget : j∉(B.packet.cell (.privateCell b ((scheduleNode S k).physicalParentCode w))).range)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hTrial : ∀ N : Finset ℕ, ∃ i∉N,
      (actualPairRankPosition S P k k b ((F b).perm k i)).1=w ∧
      (∃ m,(P.splitDigitRaw S k b ((F b).perm k i)).1=Sum.inr m) ∧
      PrintedSingleRawPortScores B (fun d=>P.exactChartDiagram S k d c) b k J i) :
    ∃ B' : PrintedActualChartFiniteState P S k x F W (A∪{⟨b,k,J⟩}), B'.packet.Includes B.packet := by
  let z := fun d=>P.exactChartDiagram S k d c
  let Good (i : ℕ) := (∃ m,(P.splitDigitRaw S k b ((F b).perm k i)).1=Sum.inr m) ∧
    PrintedSingleRawPortScores B z b k J i
  have hNoMate : ∀ i,Good i→∀ n,
      (actualPairRankPosition S P k k (!b) n).1=(actualPairRankPosition S P k k b ((F b).perm k i)).1 →
      P.vertexOwner S k k b ((F b).perm k i)≠P.vertexOwner S k k (!b) n := by
    intro i hi n _
    obtain ⟨m,hm⟩ := hi.1
    exact P.privateSplit_no_cross_owner S k b _ n m hm
  obtain ⟨i,G,hGB,hGF,hGood,hStable⟩ := B.packet.installActualPrivateSplitFromDonor B.finite
    P S k b hb (F b) w J j Good hTrial hNoMate hParent hJ hTarget
  exact ⟨B.addSinglePhysicalVertex z hZ b k J i hFresh hOldPaths G hGB hGF hStable
      hGood.2.base hGood.2.path hGood.2.lower hGood.2.upper,hGB⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchPrivateSplit_of_scores


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The same placed pair of raw vertices is scored independently by
the two restrictions, then joined as one common slot action.
No source or target assumptions on names outside the physical data. -/
def PrintedActualChartFiniteState.addCommonPhysicalVertex
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S))
    (hZ : ∀ b R,R∈W b→R.targetHolds (z b))
    (r : Rank a) (J i : Bool→ℕ)
    (hFresh : ∀ b,(⟨b,r,J b⟩ : PrintedRawPairSource)∉A)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (G : TypedPairFinitePackets a) (hGB : G.Includes B.packet) (hGF : G.facts.Finite)
    (hPlaced : ∀ b,G.stableVertex P S k r b ((F b).perm r (i b)) (J b))
    (hScore : ∀ b,PrintedSingleRawPortScores B z b r (J b) (i b)) :
    PrintedActualChartFiniteState P S k x F W
      (A ∪ ({⟨false,r,J false⟩,⟨true,r,J true⟩} : Finset (PrintedRawPairSource (a:=a)))) := by
  let sides := fun b => B.addSinglePhysicalVertex z hZ b r (J b) (i b) (hFresh b)
      hOldPaths G hGB hGF (hPlaced b) (hScore b).base (hScore b).path (hScore b).lower (hScore b).upper
  exact PrintedActualChartFiniteState.joinSides r J sides G hGF (fun _ _=>Finset.Subset.refl _)

theorem printedDispatchCommonSplit_of_scores {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (w : (scheduleNode S k).physicalParent) (J : Bool→ℕ) (j : ℕ)
    (hFresh : ∀ b,(⟨b,k,J b⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ b, ∀ p : ParentSpec k,(scheduleNode S k).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S k).physicalParentCode w) (p.parent (J b)))
    (hJ : ∀ b,(P.splitDigitRaw S k b (J b)).1=Sum.inl j)
    (hTarget : j∉(B.packet.cell (.shared ((scheduleNode S k).physicalParentCode w))).range)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hTrial : ∀ N : Finset ℕ, ∃ i : Bool→ℕ, i false∉N ∧
      (∀ b,(actualPairRankPosition S P k k b ((F b).perm k (i b))).1=w) ∧
      (∃ n,∀ b,(P.splitDigitRaw S k b ((F b).perm k (i b))).1=Sum.inl n) ∧
      ∀ b,PrintedSingleRawPortScores B (fun d=>P.exactChartDiagram S k d c) b k (J b) (i b)) :
    ∃ B' : PrintedActualChartFiniteState P S k x F W
      (A ∪ ({⟨false,k,J false⟩,⟨true,k,J true⟩} : Finset (PrintedRawPairSource (a:=a)))),
      B'.packet.Includes B.packet := by
  let z := fun d=>P.exactChartDiagram S k d c
  let Good := fun i : Bool→ℕ => ∀ b,PrintedSingleRawPortScores B z b k (J b) (i b)
  have hDonor (N : Finset ℕ) : ∃ i : Bool→ℕ, i false∉N ∧ Good i ∧
      (∀ b,(actualPairRankPosition S P k k b ((F b).perm k (i b))).1=w) ∧
      P.vertexOwner S k k false ((F false).perm k (i false)) =
        P.vertexOwner S k k true ((F true).perm k (i true)) := by
    obtain ⟨i,hi,hp,⟨n,hn⟩,hs⟩ := hTrial N
    refine ⟨i,hi,hs,hp,?_⟩
    simp [PairWindowSpec.vertexOwner,hn false,hn true,hp false,hp true]
  obtain ⟨i,G,hGB,hGF,hGood,hS⟩ := B.packet.installActualCommonSplitFromDonor B.finite
    P S k F w J j Good hDonor hParent hJ hTarget
  exact ⟨B.addCommonPhysicalVertex z hZ k J i hFresh hOldPaths G hGB hGF hS hGood,hGB⟩

/-- Prefix slots have a shared raw index. The one left placement
already fixes the right one because every compatible pair motion
has the same permutation there. The test vectors need both sides,
but only one packet cell becomes occupied. -/
theorem printedDispatchCommonPrefix_of_scores {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1<k.1) (gap : PrintedWidthTwo (L:=L) a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (hRank : IsPairedOrdinaryRank P k r false)
    (w : (scheduleNode S r).physicalParent) (J : ℕ)
    (hFresh : ∀ b,(⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 false ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hTarget : P.ordinaryDigitRaw S k r false hRank J∉
      (B.packet.cell (pairedOrdinaryCell k r false ((scheduleNode S r).physicalParentCode w))).range)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hTrial : ∀ N : Finset ℕ, ∃ i : Bool→ℕ, i false∉N ∧
      (actualPairRankPosition S P k r false ((F false).perm r (i false))).1=w ∧
      ((F true).perm r (i true)=(F false).perm r (i false)) ∧
      ∀ b,PrintedSingleRawPortScores B (fun d=>P.exactChartDiagram S k d c) b r J (i b)) :
    ∃ B' : PrintedActualChartFiniteState P S k x F W
      (A ∪ ({⟨false,r,J⟩,⟨true,r,J⟩} : Finset (PrintedRawPairSource (a:=a)))),
      B'.packet.Includes B.packet := by
  let z := fun d=>P.exactChartDiagram S k d c
  let Good (j : ℕ) := ∃ i : Bool→ℕ, i false=j ∧
    (F true).perm r (i true)=(F false).perm r (i false) ∧
    ∀ b,PrintedSingleRawPortScores B z b r J (i b)
  have hDonor (N : Finset ℕ) : ∃ i∉N,
      (actualPairRankPosition S P k r false ((F false).perm r i)).1=w ∧ Good i := by
    obtain ⟨i,hi,hp,hh,hS⟩ := hTrial N
    exact ⟨i false,hi,hp,⟨i,rfl,hh,hS⟩⟩
  obtain ⟨l,G,hGB,hGF,⟨i,hi,he,hGood⟩,hS⟩ := B.packet.installPairedOrdinaryFromDonor B.finite
    P S k r false hRank (F false) w J Good hDonor hParent hTarget
  have hp (b : Bool) : G.stableVertex P S k r b ((F b).perm r (i b)) J := by
    cases b
    · rw [hi]
      exact hS
    · intro D hDG
      have hEq : (D.installedReindex P S k false).perm r=(D.installedReindex P S k true).perm r :=
        (D.installedMotion P S gap k).sharedPrefix r hr
      rw [he,hi,←hEq]
      exact hS D hDG
  exact ⟨B.addCommonPhysicalVertex z hZ r (fun _=>J) i hFresh hOldPaths G hGB hGF hp hGood,hGB⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchCommonSplit_of_scores
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchCommonPrefix_of_scores


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The ordinary successor clause of the printed extension
hypothesis, on actual source indices, including a nonaddressed
terminal successor. A successor has at most one possible next rank;
at the terminal rank there is no upper bit condition. The lists
are free on distinct old raw endpoint indices. -/
def PrintedSideOrdinarySuccessorExtension {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S)) : Prop :=
  ∀ (b : Bool) (q r : Rank a) (hr : q.1+1=r.1),
    k.1<r.1 → IsPairedOrdinaryRank P k r b →
    ∀ (w : (scheduleNode S r).physicalParent)
      (lower : List (ℕ×Bool)) (upper : ∀ t : Rank a, r.1+1=t.1 → List (ℕ×Bool)),
      (lower.map Prod.fst).Nodup →
      (∀ t ht,((upper t ht).map Prod.fst).Nodup) →
      ∀ avoid : Finset ℕ, ∃ i∉avoid,
        (actualPairRankPosition S P k r b ((F b).perm r i)).1=w ∧
        (∀ e∈lower, occurrenceReadRaw P S k x (.bit b q r hr i e.1)=e.2) ∧
        ∀ t ht, ∀ e∈upper t ht, occurrenceReadRaw P S k x (.bit b r t ht e.1 i)=e.2

/-- One actual ordinary successor demand, away from the common
prefix/split. The bit requests and all the completed tests are
taken from the actual center. No concrete master-corpus hypothesis
is used. -/
theorem printedDispatchSideOrdinarySuccessor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (hExt : PrintedSideOrdinarySuccessorExtension S P k x F)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (z : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b z))
    (b : Bool) (q r : Rank a) (hr : q.1+1=r.1) (hgt : k.1<r.1)
    (hRank : IsPairedOrdinaryRank P k r b)
    (w : (scheduleNode S r).physicalParent) (J : ℕ)
    (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hTarget : P.ordinaryDigitRaw S k r b hRank J∉
      (B.packet.cell (pairedOrdinaryCell k r b ((scheduleNode S r).physicalParentCode w))).range)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A) :
    ∃ B' : PrintedActualChartFiniteState P S k x F W (A∪{⟨b,r,J⟩}),
      B'.packet.Includes B.packet := by
  let Z := fun c=>P.exactChartDiagram S k c z
  let lower := B.lowerPorts Z b q r hr J
  let upper (t : Rank a) (ht : r.1+1=t.1) := B.upperPorts Z b r t ht J
  let Good (i : ℕ) :=
    (∀ e∈lower, occurrenceReadRaw P S k x (.bit b q r hr i e.1)=e.2) ∧
    ∀ t ht, ∀ e∈upper t ht, occurrenceReadRaw P S k x (.bit b r t ht e.1 i)=e.2
  have hDonor (N : Finset ℕ) : ∃ i∉N,(actualPairRankPosition S P k r b ((F b).perm r i)).1=w ∧ Good i :=
    hExt b q r hr hgt hRank w lower upper
      (B.lowerPorts_nodup Z b q r hr J) (fun t ht => B.upperPorts_nodup Z b r t ht J) N
  obtain ⟨i,C,hCB,hC,hG,hPlace⟩ := B.packet.installPairedOrdinaryFromDonor B.finite
    P S k r b hRank (F b) w J Good hDonor hParent hTarget
  exact ⟨B.addOrdinarySuccessorPorts Z hZ b q r hr J i hFresh hOldPaths C hCB hC hPlace hG.1 hG.2,hCB⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchSideOrdinarySuccessor


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def PrintedRawFiniteRead.limitDemandDepth {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} :
    PrintedRawFiniteRead L S→ℕ
  | .path _ _ _ _ n _ _ => n+1
  | _ => 0


/-- Literal finite-prefix and outgoing ports for an ordinary
one-sided limit trial, under an arbitrary enumerated pair. A limit
rank has no parent chart slot, so no earlier-parent condition is
put on the donor. -/
def PrintedSideOrdinaryLimitExtension {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) : Prop :=
  ∀ (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1),
    k.1<r.1 → IsPairedOrdinaryRank P k r b →
    ∀ (word : List ℕ) (upper : ∀ t : Rank a,r.1+1=t.1→List (ℕ×Bool)),
      (∀ t ht,((upper t ht).map Prod.fst).Nodup) →
      ∀ avoid : Finset ℕ, ∃ i∉avoid,
      (∀ n (hn : n<word.length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (x b r i) : ℕ→ℕ) n=word[n]'hn) ∧
      ∀ t ht, ∀ e∈upper t ht, occurrenceReadRaw P S k x (.bit b r t ht e.1 i)=e.2

theorem printedDispatchSideOrdinaryLimit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (hExt : PrintedSideOrdinaryLimitExtension S P k x)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (hgt : k.1<r.1)
    (hRank : IsPairedOrdinaryRank P k r b)
    (w : (scheduleNode S r).physicalParent) (J : ℕ)
    (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hTarget : P.ordinaryDigitRaw S k r b hRank J∉
      (B.packet.cell (pairedOrdinaryCell k r b ((scheduleNode S r).physicalParentCode w))).range)
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A) :
    ∃ B' : PrintedActualChartFiniteState P S k x F W (A∪{⟨b,r,J⟩}), B'.packet.Includes B.packet := by
  let z := fun b=>P.exactChartDiagram S k b c
  let M := (F b).after (B.packet.installedReindex P S k b)
  let v := occurrenceReadRaw P S k z (.path b r hr J)
  let depth := (W b).toFinset.sup PrintedRawFiniteRead.limitDemandDepth
  let old := printedActualInitialPath S r hr M v depth
  let PreservedPrefix := fun i=>∀ n (hn : n<old.length),
    (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (x b r i) : ℕ→ℕ) n=old[n]'hn
  let Outgoing := fun i=>∀ (t : Rank a) (ht : r.1+1=t.1),∀ e∈B.upperPorts z b r t ht J,
    occurrenceReadRaw P S k x (.bit b r t ht e.1 i)=e.2
  have hp : parentSpec ((printedDiagramSpec S).shape r)=none := by
    change parentSpec (scheduleShape S r)=none
    rw [scheduleShape_limit S r hr]
    rfl
  have hp' : (scheduleNode S r).parent=none := ((printedDiagramAddressData S).nodeParent r).symm.trans hp
  have hd (U : Finset ℕ) : ∃ i∉U,(actualPairRankPosition S P k r b ((F b).perm r i)).1=w ∧
      PreservedPrefix i ∧ Outgoing i := by
    obtain ⟨i,hi,hPfx,hU⟩ := hExt b r hr hgt hRank old
      (fun t ht => B.upperPorts z b r t ht J) (fun t ht=>B.upperPorts_nodup z b r t ht J) U
    let T := actualPairRankPosition S P k r b
    let u := (F b).perm r i
    let v := T.symm (w,(T u).2)
    have hT (m : ℕ) : (scheduleNode S r).physicalParentCode (T m).1=
        printedNodePhysicalParent (scheduleNode S r) m := by
      unfold T actualPairRankPosition printedNodePhysicalParent
      rw [NodeChart.pairPosition_parentSlot]
    have h := (hT u).trans ((printedNodePhysicalParent_none (scheduleNode S r) hp' u v).trans (hT v).symm)
    rw [show T v=(w,(T u).2) from T.apply_symm_apply _] at h
    exact ⟨i,hi,(scheduleNode S r).physicalParentCode.injective h,hPfx,hU⟩
  have hDonor : ∃ (i : ℕ) (G : TypedPairFinitePackets a),G.Includes B.packet ∧ G.facts.Finite ∧
      PreservedPrefix i ∧ Outgoing i ∧ G.stableVertex P S k r b ((F b).perm r i) J := by
    obtain ⟨i,G,hGB,hGF,hBit,hS⟩ := B.packet.installPairedOrdinaryFromDonor B.finite
      P S k r b hRank (F b) w J (fun i=>PreservedPrefix i ∧ Outgoing i) hd (by simp [hp']) hTarget
    exact ⟨i,G,hGB,hGF,hBit.1,hBit.2,hS⟩
  obtain ⟨i,G,hGB,hGF,hOld,hUpper,hStable⟩ := hDonor
  refine ⟨B.addSinglePhysicalVertex z hZ b r J i hFresh hOldPaths G hGB hGF hStable ?_ ?_ ?_ hUpper,hGB⟩
  · intro hZero
    exact (Ordinal.not_isSuccLimit_zero (hZero ▸ hr)).elim
  · intro hr' l n u m hReq hRung
    have hn : n<old.length := by
      rw [show old.length=depth from printedActualInitialPath_length S r hr M v depth]
      exact Finset.le_sup (f:=PrintedRawFiniteRead.limitDemandDepth) (List.mem_toFinset.mpr hReq)
    let R := (scheduleLadder L r hr n).1
    let o := renderedFinitePrefixNode old ⟨n,hn⟩ (S.words r)
    have hM : M.perm R o=prefixRead n (S.words r n) v :=
      printedActualInitialPath_reads S r hr M v depth ⟨n,hn⟩
    have hm : prefixRead n (S.words r n) v=m := hZ b _ hReq
    have hB : M.perm R (B.pick b R m)=m :=
      B.placed b R m hRung B.packet (fun _=>Finset.Subset.refl _)
    have e : o=B.pick b R m := (M.perm R).injective (hM.trans (hm.trans hB.symm))
    have hSource := printedOriginalPathRequest_of_prefix S r hr (x b) old i J hOld n hn m
    change prefixRead n (S.words r n) (occurrenceReadRaw P S k x (.path b r hr' i))=o at hSource
    exact hSource.trans e
  · intro q h
    exact (Order.not_isSuccLimit_add_one q.1 (h.symm ▸ hr)).elim


end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchSideOrdinaryLimit


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

abbrev IdPair := fun _ : Bool=>printedIdReindexing (printedDiagramSpec S)

def PhysicallyClean (T : PrintedPairedChronologicalBlueprint S P k x B U)
    {n : ℕ} (C : T.Stage n) : Prop :=
  ∀ d∈C.packet.realRawAnchors S P k C.finite,
    d.motionImage (C.packet.installedReindex P S k)∈T.active n

abbrev PrefixTrial (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (r : Rank a) (j : ℕ) : Prop :=
  ∀ N : Finset ℕ, ∃ i : Bool→ℕ, i false∉N ∧
    (actualPairRankPosition S P k r false (((IdPair (S:=S)) false).perm r (i false))).1 =
      C.packet.prospectiveParent P S k r false j ∧
    ((IdPair (S:=S) true).perm r (i true)=(IdPair (S:=S) false).perm r (i false)) ∧
    ∀ b,PrintedSingleRawPortScores C (fun d=>P.exactChartDiagram S k d T.center) b r j (i b)

abbrev SharedSplitTrial (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (J : Bool→ℕ) : Prop :=
  ∀ N : Finset ℕ, ∃ i : Bool→ℕ, i false∉N ∧
    (∀ b,(actualPairRankPosition S P k k b ((IdPair (S:=S) b).perm k (i b))).1 =
      C.packet.prospectiveParent P S k k false (J false)) ∧
    (∃ m,∀ b,(P.splitDigitRaw S k b ((IdPair (S:=S) b).perm k (i b))).1=Sum.inl m) ∧
    ∀ b,PrintedSingleRawPortScores C (fun d=>P.exactChartDiagram S k d T.center) b k (J b) (i b)

abbrev PrivateSplitTrial (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (b : Bool) (j : ℕ) : Prop :=
  ∀ N : Finset ℕ, ∃ i∉N,
    (actualPairRankPosition S P k k b ((IdPair (S:=S) b).perm k i)).1 =
      C.packet.prospectiveParent P S k k b j ∧
    (∃ m,(P.splitDigitRaw S k b ((IdPair (S:=S) b).perm k i)).1=Sum.inr m) ∧
    PrintedSingleRawPortScores C (fun d=>P.exactChartDiagram S k d T.center) b k j i

structure LiteralOrdinaryTrials (T : PrintedPairedChronologicalBlueprint S P k x B U) : Prop where
  prefixDonor : ∀ n : Fin T.order.length,∀ C : T.Stage n.1,∀ r : Rank a,r.1<k.1 →
    ∀ j,(⟨false,r,j⟩ : PrintedRawPairSource (a:=a))∈T.R →
      T.order.get n=principal S P k ⟨false,r,j⟩ → T.PrefixTrial C r j
  sharedSplit : ∀ n : Fin T.order.length,∀ C : T.Stage n.1,∀ J : Bool→ℕ,
    (∀ b,(⟨b,k,J b⟩ : PrintedRawPairSource (a:=a))∈T.R) →
    (∀ b,P.splitCommonRaw S k b (J b)) →
    P.vertexOwner S k k false (J false)=P.vertexOwner S k k true (J true) →
    T.order.get n=principal S P k ⟨false,k,J false⟩ → T.SharedSplitTrial C J
  privateSplit : ∀ n : Fin T.order.length,∀ C : T.Stage n.1,∀ b j m,
    (P.splitDigitRaw S k b j).1=Sum.inr m →
    (⟨b,k,j⟩ : PrintedRawPairSource (a:=a))∈T.R →
    T.order.get n=principal S P k ⟨b,k,j⟩ → T.PrivateSplitTrial C b j
  sideSuccessor : PrintedSideOrdinarySuccessorExtension S P k x (IdPair (S:=S))
  sideLimit : PrintedSideOrdinaryLimitExtension S P k x

private def retargetOrdinaryRoster {A₁ A₂ : Finset (PrintedRawPairSource (a:=a))}
    {T : PrintedPairedChronologicalBlueprint S P k x B U}
    (D : PrintedActualChartFiniteState P S k x (IdPair (S:=S)) T.W A₁) (h : A₂=A₁) :
    PrintedActualChartFiniteState P S k x (IdPair (S:=S)) T.W A₂ where
  packet := D.packet
  finite := D.finite
  pick := D.pick
  placed := fun b r j hj=>D.placed b r j (h ▸ hj)
  scores := fun b q hq hAll=>D.scores b q hq (fun v hv=>h ▸ hAll v hv)

abbrev SameOwnerStage (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (d : PrintedRawPairSource (a:=a)) : Prop :=
  T.active (n.1+1)=T.active n.1 ∪ T.R.filter (fun e=>d.SameOwner S P k e)

theorem dispatchPrefixVertex (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (trials : T.LiteralOrdinaryTrials)
    (n : Fin T.order.length) (C : T.Stage n.1) (clean : T.PhysicallyClean C)
    (b : Bool) (r : Rank a) (j : ℕ) (hr : r.1<k.1)
    (hd : (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈T.R)
    (hne : (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∉T.active n.1)
    (h : T.order.get n=principal S P k ⟨b,r,j⟩) (hf : T.SameOwnerStage n ⟨b,r,j⟩) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet := by
  have ha (b' : Bool) := PrintedRawPairSource.prefix_owner_both S P k r b b' j hr
  have hm (b' : Bool) := T.ownerClosed _ hd _ (ha b')
  have hFresh (b' : Bool) := T.owner_fiber_fresh n.1 _ _ hne (ha b')
  have hv : T.order.get n=principal S P k ⟨false,r,j⟩ :=
    h.trans (principal_sameOwner S P k _ _ (ha false))
  have hRank : (⟨false,r,j⟩ : PrintedRawPairSource (a:=a)).rank=(T.order.get n).rank :=
    (principal_rank S P k ⟨false,r,j⟩).symm.trans (congrArg rank hv.symm)
  let w := C.packet.prospectiveParent P S k r false j
  let H : IsPairedOrdinaryRank P k r false := Or.inl hr
  have hp := TypedPairFinitePackets.prospectiveParent_held C false r j
    (T.vertex_active_parent n ⟨false,r,j⟩ (hm false) hRank)
  have ht := C.packet.ordinary_target_fresh_of_clean P S k C.finite _ clean false r j (hFresh false) H
  obtain ⟨D,hD⟩ := printedDispatchCommonPrefix_of_scores S P k r hr gap x (IdPair (S:=S)) T.W _
    C T.center T.centerReads H w j hFresh hp ht (T.active_path_rungs n.1)
    (trials.prefixDonor n C r hr j (hm false) hv)
  have e := hf.trans (congrArg (T.active n.1 ∪ ·) (T.vertex_fiber_both ⟨b,r,j⟩ hd r (fun _=>j) ha))
  exact ⟨retargetOrdinaryRoster D e,hD⟩

theorem dispatchPrivateSplitVertex (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (trials : T.LiteralOrdinaryTrials)
    (n : Fin T.order.length) (C : T.Stage n.1) (clean : T.PhysicallyClean C)
    (b : Bool) (J j : ℕ) (hb : P.privatePart b=true)
    (hj : (P.splitDigitRaw S k b J).1=Sum.inr j)
    (hd : (⟨b,k,J⟩ : PrintedRawPairSource (a:=a))∈T.R)
    (hne : (⟨b,k,J⟩ : PrintedRawPairSource (a:=a))∉T.active n.1)
    (h : T.order.get n=principal S P k ⟨b,k,J⟩) (hf : T.SameOwnerStage n ⟨b,k,J⟩) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet := by
  have hRank : (⟨b,k,J⟩ : PrintedRawPairSource (a:=a)).rank=(T.order.get n).rank :=
    (principal_rank S P k ⟨b,k,J⟩).symm.trans (congrArg rank h.symm)
  let w := C.packet.prospectiveParent P S k k b J
  have hp := TypedPairFinitePackets.prospectiveParent_held C b k J
    (T.vertex_active_parent n ⟨b,k,J⟩ hd hRank)
  have ht := C.packet.privateSplit_target_fresh_of_clean P S k C.finite _ clean b J j hne hb hj
  obtain ⟨D,hD⟩ := printedDispatchPrivateSplit_of_scores S P k x (IdPair (S:=S)) T.W _
    C T.center T.centerReads b hb w J j hne hp hj ht (T.active_path_rungs n.1)
    (trials.privateSplit n C b J j hj hd h)
  have e := hf.trans (congrArg (T.active n.1 ∪ ·)
    (T.vertex_fiber_single ⟨b,k,J⟩ hd (fun d hd=>PrintedRawPairSource.sameOwner_privateSplit_eq S P k b J j hj d hd)))
  exact ⟨retargetOrdinaryRoster D e,hD⟩

theorem dispatchSharedSplitVertex (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (trials : T.LiteralOrdinaryTrials)
    (n : Fin T.order.length) (C : T.Stage n.1) (clean : T.PhysicallyClean C)
    (b : Bool) (i : ℕ) (hi : P.splitCommonRaw S k b i)
    (hd : (⟨b,k,i⟩ : PrintedRawPairSource (a:=a))∈T.R)
    (hne : (⟨b,k,i⟩ : PrintedRawPairSource (a:=a))∉T.active n.1)
    (h : T.order.get n=principal S P k ⟨b,k,i⟩) (hf : T.SameOwnerStage n ⟨b,k,i⟩) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet := by
  choose J hCom hOwner using (fun c=>P.sharedSplit_has_side_alias S k b c i hi)
  have ha (c : Bool) : (⟨b,k,i⟩ : PrintedRawPairSource (a:=a)).SameOwner S P k ⟨c,k,J c⟩ :=
    ⟨rfl,(hOwner c).symm⟩
  have hF (c : Bool) := T.owner_fiber_fresh n.1 _ _ hne (ha c)
  have hm (c : Bool) := T.ownerClosed _ hd _ (ha c)
  have hv (c : Bool) := h.trans (principal_sameOwner S P k _ _ (ha c))
  obtain ⟨j,hj⟩ := hi
  have hJ (c : Bool) : (P.splitDigitRaw S k c (J c)).1=Sum.inl j :=
    (PrintedRawPairSource.sharedSplit_sameOwner_data S P k b c i (J c) j hj (hOwner c).symm).1
  have he := (hOwner false).trans (hOwner true).symm
  let w := C.packet.prospectiveParent P S k k false (J false)
  have hp (c : Bool) : ∀ p : ParentSpec k,(scheduleNode S k).parent=some p →
      C.packet.stableVertex P S k p.rank.1 c ((scheduleNode S k).physicalParentCode w) (p.parent (J c)) := by
    have e := T.sharedSplit_commonParents C gap J hCom he c
    change C.packet.prospectiveParent P S k k c (J c)=w at e
    rw [←e]
    have hRank : (⟨c,k,J c⟩ : PrintedRawPairSource (a:=a)).rank=(T.order.get n).rank :=
      (principal_rank S P k ⟨c,k,J c⟩).symm.trans (congrArg rank (hv c).symm)
    exact TypedPairFinitePackets.prospectiveParent_held C c k (J c)
      (T.vertex_active_parent n ⟨c,k,J c⟩ (hm c) hRank)
  have ht := C.packet.sharedSplit_target_fresh_of_clean P S k C.finite _ clean
    false (J false) j (hF false) (hJ false)
  obtain ⟨D,hD⟩ := printedDispatchCommonSplit_of_scores S P k x (IdPair (S:=S)) T.W _
    C T.center T.centerReads w J j hF hp hJ ht (T.active_path_rungs n.1)
    (trials.sharedSplit n C J hm hCom he (hv false))
  have e := hf.trans (congrArg (T.active n.1 ∪ ·) (T.vertex_fiber_both ⟨b,k,i⟩ hd k J ha))
  exact ⟨retargetOrdinaryRoster D e,hD⟩

theorem dispatchSideOrdinaryVertex (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (trials : T.LiteralOrdinaryTrials)
    (n : Fin T.order.length) (C : T.Stage n.1) (clean : T.PhysicallyClean C)
    (b : Bool) (r : Rank a) (j : ℕ) (hgt : k.1<r.1) (hOrd : IsPairedOrdinaryRank P k r b)
    (hd : (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈T.R)
    (hne : (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∉T.active n.1)
    (h : T.order.get n=principal S P k ⟨b,r,j⟩) (hf : T.SameOwnerStage n ⟨b,r,j⟩) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet := by
  let w := C.packet.prospectiveParent P S k r b j
  have hRank : (⟨b,r,j⟩ : PrintedRawPairSource (a:=a)).rank=(T.order.get n).rank :=
    (principal_rank S P k ⟨b,r,j⟩).symm.trans (congrArg rank h.symm)
  have hp := TypedPairFinitePackets.prospectiveParent_held C b r j
    (T.vertex_active_parent n ⟨b,r,j⟩ hd hRank)
  have ht := C.packet.ordinary_target_fresh_of_clean P S k C.finite _ clean b r j hne hOrd
  have e := hf.trans (congrArg (T.active n.1 ∪ ·)
    (T.vertex_fiber_single ⟨b,r,j⟩ hd (fun d hd=>PrintedRawPairSource.sameOwner_above_eq S P k _ _ hgt hd)))
  rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with hr|⟨q,hq⟩|hr
  · exact ((zero_le : (0:Ordinal)≤k.1).not_gt (hr ▸ hgt)).elim
  · rw [Order.succ_eq_add_one] at hq
    let Q : Rank a := ⟨q,((lt_add_one q).trans_eq hq).trans r.2⟩
    obtain ⟨D,hD⟩ := printedDispatchSideOrdinarySuccessor S P k x (IdPair (S:=S)) trials.sideSuccessor
      T.W _ C T.center T.centerReads b Q r hq hgt hOrd w j hne hp ht (T.active_path_rungs n.1)
    exact ⟨retargetOrdinaryRoster D e,hD⟩
  · obtain ⟨D,hD⟩ := printedDispatchSideOrdinaryLimit S P k x (IdPair (S:=S)) trials.sideLimit
      T.W _ C T.center T.centerReads b r hr hgt hOrd w j hne ht (T.active_path_rungs n.1)
    exact ⟨retargetOrdinaryRoster D e,hD⟩

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.dispatchPrefixVertex
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.dispatchPrivateSplitVertex
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.dispatchSharedSplitVertex
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.dispatchSideOrdinaryVertex

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- Only the two genuine within-class member actions remain in the
registry-dependent part of the vertex dispatcher. New class actions
are separate, and a forced singleton never enters this interface. -/
structure ExistingClassVertexActions (T : PrintedPairedChronologicalBlueprint S P k x B U) : Prop where
  firstMember : ∀ n : Fin T.order.length,∀ C : T.Stage n.1, T.Registry C → T.PhysicallyClean C →
    ∀ d : PrintedRawPairSource (a:=a),d∈T.R → d∉T.active n.1 →
    d.rank.1=k.1+1 → P.privatePart d.side=true →
    T.order.get n=principal S P k d → T.SameOwnerStage n d →
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet
  extraMember : ∀ n : Fin T.order.length,∀ C : T.Stage n.1, T.Registry C → T.PhysicallyClean C →
    ∀ d : PrintedRawPairSource (a:=a),d∈T.R → d∉T.active n.1 →
    d.rank.1=k.1+2 → P.extra d.side=true →
    T.order.get n=principal S P k d → T.SameOwnerStage n d →
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet

/-- The literal chronological vertex step with reachable physical
cleanliness. Old vertices are no-ops, and all ordinary slots invoke
their proved physical donor-installers. The unfilled member
callbacks have exactly the two named within-class domains. -/
theorem dispatchVertex_of_literalTrials (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (trials : T.LiteralOrdinaryTrials)
    (members : T.ExistingClassVertexActions)
    (n : Fin T.order.length) (C : T.Stage n.1) (reg : T.Registry C) (clean : T.PhysicallyClean C)
    (r : Rank a) (v : PrintedVertexOwner) (h : T.order.get n=.vertex r v) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet := by
  obtain ⟨d,hd,he,role,hFiber⟩ := T.vertex_stage_fiber n r v h
  by_cases hOld : d∈T.active n.1
  · exact T.vertex_stage_noop n C d hOld hFiber
  have hp : T.order.get n=principal S P k d := h.trans he.symm
  rcases d with ⟨b,t,j⟩
  cases role with
  | «prefix» hr => exact T.dispatchPrefixVertex gap trials n C clean b t j hr hd hOld hp hFiber
  | sharedSplit ht hj =>
    change t=k at ht
    subst t
    exact T.dispatchSharedSplitVertex gap trials n C clean b j hj hd hOld hp hFiber
  | privateSplit ht m hj hb =>
    change t=k at ht
    subst t
    exact T.dispatchPrivateSplitVertex trials n C clean b j m hb hj hd hOld hp hFiber
  | firstMember ht hb =>
    exact members.firstMember n C reg clean ⟨b,t,j⟩ hd hOld ht hb hp hFiber
  | extraMember ht hb =>
    exact members.extraMember n C reg clean ⟨b,t,j⟩ hd hOld ht hb hp hFiber
  | nextOrdinary ht hb =>
    have hr : k.1+1<t.1 := by
      change t.1=k.1+2 at ht
      rw [ht,←one_add_one_eq_two,←add_assoc]
      exact lt_add_one _
    have hOrd : IsPairedOrdinaryRank P k t b :=
      Or.inr ⟨hr,fun h=>Bool.false_ne_true (hb.symm.trans h.2)⟩
    exact T.dispatchSideOrdinaryVertex trials n C clean b t j ((lt_add_one _).trans hr) hOrd hd hOld hp hFiber
  | above hr =>
    have bh : k.1+1<k.1+2 := by
      rw [←one_add_one_eq_two,←add_assoc]
      exact lt_add_one _
    have hOrd : IsPairedOrdinaryRank P k t b := Or.inr ⟨bh.trans hr,fun h=>hr.ne h.1.symm⟩
    exact T.dispatchSideOrdinaryVertex trials n C clean b t j ((lt_add_one _).trans (bh.trans hr))
      hOrd hd hOld hp hFiber

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.dispatchVertex_of_literalTrials
