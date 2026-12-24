import IUPrintedPairedOldReconstructionStock

universe u


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PrintedRawPairSource.motionImage_surjective {a : Ordinal.{u}} {D : DiagramSpec a}
    (F : Bool → RawReindexing D) : Surjective (PrintedRawPairSource.motionImage F) := by
  rintro ⟨b,r,j⟩
  refine ⟨⟨b,r,((F b).perm r).symm j⟩,?_⟩
  exact congrArg (fun i => (⟨b,r,i⟩ : PrintedRawPairSource (a:=a))) (((F b).perm r).apply_symm_apply j)

theorem PairWindowSpec.PhysicalPairMotion.image_sameOwner_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (d e : PrintedRawPairSource (a:=a)) :
    (d.motionImage M.side).SameOwner S P k (e.motionImage M.side) ↔ d.SameOwner S P k e := by
  rcases d with ⟨b,r,i⟩
  rcases e with ⟨c,t,j⟩
  by_cases hr : r=t
  · subst t
    simpa only [PrintedRawPairSource.SameOwner,PrintedRawPairSource.motionImage,true_and] using
      M.vertex r b c i j
  · simp [PrintedRawPairSource.SameOwner,PrintedRawPairSource.motionImage,hr]

theorem PairWindowSpec.PhysicalPairMotion.image_forcedFirstSingleton_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (d e : PrintedRawPairSource (a:=a)) :
    (d.motionImage M.side).ForcedFirstSingleton S P k (e.motionImage M.side) ↔
      d.ForcedFirstSingleton S P k e := by
  rcases d with ⟨b,r,i⟩
  rcases e with ⟨c,t,j⟩
  constructor
  · rintro ⟨hd,he,hS,hEq⟩
    have H : t=r := Subtype.ext (show t.1=r.1 from he.trans hd.symm)
    subst t
    exact ⟨hd,he,hS,(M.first r hd b c i j).mp hEq⟩
  · rintro ⟨hd,he,hS,hEq⟩
    have H : t=r := Subtype.ext (show t.1=r.1 from he.trans hd.symm)
    subst t
    exact ⟨hd,he,hS,(M.first r hd b c i j).mpr hEq⟩

theorem PairWindowSpec.PhysicalPairMotion.image_parent
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a}
    (M : P.PhysicalPairMotion S k) (d : PrintedRawPairSource (a:=a))
    (p : ParentSpec d.rank) (hp : (scheduleNode S d.rank).parent=some p) :
    (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a)).motionImage M.side =
      ⟨d.side,p.rank.1,p.parent (d.motionImage M.side).index⟩ := by
  exact congrArg (fun j => (⟨d.side,p.rank.1,j⟩ : PrintedRawPairSource (a:=a)))
    ((M.side d.side).parent d.rank p (((printedDiagramAddressData S).nodeParent d.rank).trans hp) d.index).symm

/-- The exact target image of the actual temporary completion is closed under the
same three physical demand relations as the frozen source. No new choice or
comparison of semantic values is imposed when the roster moves. -/
theorem PrintedPacketAnchorFreeze.targetRoster_closed
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (F : PrintedPacketAnchorFreeze S P k B hB A) (gap : PrintedWidthTwo (L:=L) a) :
    (∀ d∈F.targetRoster,∀ e,d.SameOwner S P k e → e∈F.targetRoster) ∧
    (∀ d∈F.targetRoster,∀ e,d.ForcedFirstSingleton S P k e → e∈F.targetRoster) ∧
    (∀ d∈F.targetRoster,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈F.targetRoster) := by
  let M := B.installedMotion P S gap k
  have hImage (d : PrintedRawPairSource (a:=a)) :
      d∈F.targetRoster ↔ ∃ e∈F.roster,e.motionImage M.side=d :=
    Finset.mem_image
  refine ⟨?_,?_,?_⟩
  · intro d hd e he
    obtain ⟨d',hd',rfl⟩ := (hImage d).mp hd
    obtain ⟨e',rfl⟩ := PrintedRawPairSource.motionImage_surjective M.side e
    exact (hImage _).mpr ⟨e',F.closedOwner d' hd' e' ((M.image_sameOwner_iff d' e').mp he),rfl⟩
  · intro d hd e he
    obtain ⟨d',hd',rfl⟩ := (hImage d).mp hd
    obtain ⟨e',rfl⟩ := PrintedRawPairSource.motionImage_surjective M.side e
    exact (hImage _).mpr ⟨e',F.closedSingleton d' hd' e'
      ((M.image_forcedFirstSingleton_iff d' e').mp he),rfl⟩
  · intro d hd p hp
    obtain ⟨d',hd',rfl⟩ := (hImage d).mp hd
    exact (hImage _).mpr ⟨_,F.closedParent d' hd' p hp,M.image_parent d' p hp⟩

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

namespace PrintedActualOldPathSeed
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite} {z : Bool→Diagram (printedDiagramSpec S)}

def targetTail (Z : PrintedActualOldPathSeed S P k gap B hB z) (c : P.ExactPairChart S k) (top : ℕ) :
    Finset (PrintedRawPairSource (a:=a)) :=
  let _ (m : Option Bool) : Finite (Z.branches.bank m).index := (Z.branches.bank m).finite
  let Index := Σ m : Option Bool, (Z.branches.bank m).index ×
    {n : Fin (top+1) // Z.cutoff.depth≤n.1} × {b : Bool // m=none ∨ m=some b}
  let f : Index → PrintedRawPairSource (a:=a) := fun q=>
    ⟨q.2.2.2.1,(Z.branches.bank q.1).rung q.2.1 q.2.2.1.1.1,
      prefixRead q.2.2.1.1.1 (S.words ((Z.branches.bank q.1).rank q.2.1) q.2.2.1.1.1)
        (Z.continuation c q.1 q.2.1)⟩
  (Set.finite_range f).toFinset

theorem mem_targetTail (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (top : ℕ) (d : PrintedRawPairSource (a:=a)) :
    d∈Z.targetTail c top ↔ ∃ m i n b,Z.cutoff.depth≤n ∧ n≤top ∧ (m=none ∨ m=some b) ∧
      d=⟨b,(Z.branches.bank m).rung i n,
        prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)⟩ := by
  unfold targetTail
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨m,i,n,b⟩,rfl⟩
    exact ⟨m,i,n.1.1,b.1,n.2,Nat.le_of_lt_succ n.1.2,b.2,rfl⟩
  · rintro ⟨m,i,n,b,hn,hTop,hB,rfl⟩
    exact ⟨⟨m,i,⟨⟨n,Nat.lt_succ_of_le hTop⟩,hn⟩,⟨b,hB⟩⟩,rfl⟩

theorem targetTail_isSuccessor (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (top : ℕ) (d : PrintedRawPairSource (a:=a)) (hd : d∈Z.targetTail c top) :
    ∃ r,r+1=d.rank.1 := by
  obtain ⟨m,i,n,_,_,_,_,rfl⟩ := (Z.mem_targetTail c top d).mp hd
  exact S.successors _ ((Z.branches.bank m).lim i) n

theorem targetTail_not_adjacent_roster (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (top : ℕ) (d e : PrintedRawPairSource (a:=a))
    (hd : d∈Z.targetTail c top) (he : e∈Z.frozen.targetRoster ∪ Z.targetTail c top) :
    d.rank.1+1≠e.rank.1 ∧ e.rank.1+1≠d.rank.1 := by
  obtain ⟨m,i,n,_,hn,_,_,rfl⟩ := (Z.mem_targetTail c top d).mp hd
  let K := Z.branches.bank
  have no (m' : Option Bool) (j : (K m').index) (p : ℕ) :
      ((K m).rung i n).1+1≠((K m').rung j p).1 ∧
        ((K m').rung j p).1+1≠((K m).rung i n).1 :=
    ⟨printedAddressRungs_no_adjacent gap ((K m).rank i) ((K m').rank j)
      ((K m).lim i) ((K m').lim j) n p,
      printedAddressRungs_no_adjacent gap ((K m').rank j) ((K m).rank i)
      ((K m').lim j) ((K m).lim i) p n⟩
  rcases Finset.mem_union.mp he with he|he
  · obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp he
    rcases Z.noOtherNew e' he' with h|h
    · have H := Z.cutoff.independent m i n hn e'.rank.1
        (Or.inr (Finset.mem_image.mpr ⟨e',h,rfl⟩))
      exact ⟨H.2.2,Ne.symm H.2.1⟩
    · obtain ⟨m',i',n',_,he⟩ := h
      change ((K m).rung i n).1+1≠e'.rank.1 ∧ e'.rank.1+1≠((K m).rung i n).1
      rw [←he]
      exact no m' i' n'
  · obtain ⟨m',i',n',_,_,_,_,rfl⟩ := (Z.mem_targetTail c top e).mp he
    exact no m' i' n'

theorem frozenTarget_stable_inverse (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (C : TypedPairFinitePackets a) (hCZ : C.Includes Z.frozen.C)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈Z.frozen.targetRoster) :
    C.stableVertex P S k d.rank d.side
      ((C.installedReindex P S k d.side).perm d.rank |>.symm d.index) d.index := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
  have hp := Z.frozen.C.stableVertex_mono C hCZ P S k _ _ _ _ (Z.frozen.stable e he)
  have hEq := hp C (fun _=>Finset.Subset.refl _)
  change C.stableVertex P S k e.rank e.side
    (((C.installedReindex P S k e.side).perm e.rank).symm
      ((B.installedReindex P S k e.side).perm e.rank e.index))
    ((B.installedReindex P S k e.side).perm e.rank e.index)
  rw [←hEq,Equiv.symm_apply_apply]
  rw [hEq]
  exact hp

theorem activeTarget_stable_inverse (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (C : TypedPairFinitePackets a) (hCZ : C.Includes Z.frozen.C) (top : ℕ)
    (hInstall : ∀ m i n,n≤top → ∀ b,(m=none ∨ m=some b) →
        C.stableVertex P S k ((Z.branches.bank m).rung i n) b ((Z.branches.bank m).src i n)
          (prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)))
    (d : PrintedRawPairSource (a:=a)) (hd : d∈Z.frozen.targetRoster ∪ Z.targetTail c top) :
    C.stableVertex P S k d.rank d.side
      ((C.installedReindex P S k d.side).perm d.rank |>.symm d.index) d.index := by
  rcases Finset.mem_union.mp hd with h|h
  · exact Z.frozenTarget_stable_inverse C hCZ d h
  · obtain ⟨m,i,n,b,_,hlt,hb,rfl⟩ := (Z.mem_targetTail c top d).mp h
    have hp := hInstall m i n hlt b hb
    have hEq := hp C (fun _=>Finset.Subset.refl _)
    dsimp only
    rw [←hEq,Equiv.symm_apply_apply]
    rw [hEq]
    exact hp

end PrintedActualOldPathSeed
end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

namespace PrintedActualOldPathSeed

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {z : Bool→Diagram (printedDiagramSpec S)}

/-- The actual early rung, read in the dense center, remains in the frozen
target roster. The source-prefix membership here is the exact projection of
the old seed construction, not a consequence of a stable permutation value. -/
theorem earlyTargetPrefix_mem (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k)
    (hPrefixes : printedOldPathSourcePrefixes Z.branches.bank Z.cutoff.depth ⊆ Z.frozen.roster)
    (hFix : ∀ m i n,n<Z.cutoff.depth →
      prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)=
        (Z.branches.bank m).tgt i n)
    (m : Option Bool) (i : (Z.branches.bank m).index) (n : ℕ) (hn : n<Z.cutoff.depth)
    (b : Bool) (hb : m=none ∨ m=some b) :
    (⟨b,(Z.branches.bank m).rung i n,
      prefixRead n (S.words ((Z.branches.bank m).rank i) n)
        (Z.continuation c m i)⟩ : PrintedRawPairSource (a:=a))∈Z.frozen.targetRoster := by
  let K := Z.branches.bank
  let s := printedOldPathModeSide m
  let d : PrintedRawPairSource (a:=a) := ⟨s,(K m).rung i n,(K m).src i n⟩
  have hd := hPrefixes ((printedOldPathSourcePrefixes_mem K Z.cutoff.depth d).mpr
    ⟨m,i,n,hn,rfl⟩)
  have ht : (⟨s,(K m).rung i n,(K m).tgt i n⟩ : PrintedRawPairSource (a:=a))∈
      Z.frozen.targetRoster := by
    refine Finset.mem_image.mpr ⟨d,hd,?_⟩
    exact congrArg (fun j=>(⟨s,(K m).rung i n,j⟩ : PrintedRawPairSource (a:=a)))
      (Z.branches.prefix_warp m i n)
  rw [hFix m i n hn]
  rcases hb with h|h
  · have hMode := Z.branches.mode_limit m i
    rw [ite_eq_left h] at hMode
    have hr : ((K m).rung i n).1<k.1 :=
      (scheduleLadder L ((K m).rank i) ((K m).lim i) n).2.trans_le hMode
    exact (Z.frozen.targetRoster_closed gap).1 _ ht _ ⟨rfl,by
      change P.vertexOwner S k ((K m).rung i n) s ((K m).tgt i n) =
        P.vertexOwner S k ((K m).rung i n) b ((K m).tgt i n)
      simp only [PairWindowSpec.vertexOwner,ite_eq_left hr]⟩
  · have hs : s=b := by simp [s,printedOldPathModeSide,h]
    simpa only [hs] using ht

/-- Late common rungs carry both aliases, while late side rungs have no
cross-side aliases; no late rung can occupy the first-class rank. -/
theorem targetTail_closed_roles (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (top : ℕ) :
    (∀ d∈Z.targetTail c top,∀ e,d.SameOwner S P k e→e∈Z.targetTail c top) ∧
    (∀ d∈Z.targetTail c top,∀ e,¬ d.ForcedFirstSingleton S P k e) := by
  have h01 : k.1<k.1+1 := lt_add_one _
  have h12 : k.1+1<k.1+2 := by
    simpa only [add_assoc,one_add_one_eq_two] using (lt_add_one (k.1+1))
  constructor
  · intro d hd e hO
    obtain ⟨m,i,n,b,hn,hTop,hb,rfl⟩ := (Z.mem_targetTail c top d).mp hd
    rcases e with ⟨s,r,j⟩
    obtain ⟨hR,hO⟩ := hO
    change (Z.branches.bank m).rung i n=r at hR
    subst r
    let w := prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)
    let r := (Z.branches.bank m).rung i n
    change P.vertexOwner S k r b w=P.vertexOwner S k r s j at hO
    have hSafe := Z.cutoff.safe m i n hn
    rcases hb with h|h
    · rw [ite_eq_left h] at hSafe
      change r.1<k.1 at hSafe
      have hW : w=j := PrintedVertexOwner.prefix.inj (by
        simpa only [PairWindowSpec.vertexOwner,ite_eq_left hSafe] using hO)
      exact (Z.mem_targetTail c top _).mpr ⟨m,i,n,s,hn,hTop,Or.inl h,
        congrArg (fun u=>(⟨s,r,u⟩ : PrintedRawPairSource (a:=a))) hW.symm⟩
    · have hSome : m≠none := fun e => Option.some_ne_none b (h.symm.trans e)
      rw [ite_eq_right hSome] at hSafe
      have hr : k.1<r.1 := (h01.trans h12).trans hSafe
      have hr' : r≠k := fun e=> hr.ne (congrArg Subtype.val e).symm
      have hEq : b=s ∧ w=j := PrintedVertexOwner.side.inj (by
        simpa only [PairWindowSpec.vertexOwner,ite_eq_right hr.not_gt,ite_eq_right hr'] using hO)
      exact (Z.mem_targetTail c top _).mpr ⟨m,i,n,s,hn,hTop,
        Or.inr (h.trans (congrArg some hEq.1)),
        congrArg (fun u=>(⟨s,r,u⟩ : PrintedRawPairSource (a:=a))) hEq.2.symm⟩
  · intro d hd e hS
    obtain ⟨m,i,n,b,hn,_,hb,rfl⟩ := (Z.mem_targetTail c top d).mp hd
    obtain ⟨hd,_,_,_⟩ := hS
    have hSafe := Z.cutoff.safe m i n hn
    rcases hb with h|h
    · rw [ite_eq_left h] at hSafe
      exact (hSafe.trans h01).ne hd
    · have hSome : m≠none := fun e => Option.some_ne_none b (h.symm.trans e)
      rw [ite_eq_right hSome] at hSafe
      exact (h12.trans hSafe).ne hd.symm

/-- The physical active roster used to trim the temporary packet is
closed under actual parent reads and both kinds of physical occurrence
closure. The very first late rung takes its parent from the old bank;
subsequent ones take it from the same retargeted path in the tail. -/
theorem activeTarget_closed (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (top : ℕ)
    (hPrefixes : printedOldPathSourcePrefixes Z.branches.bank Z.cutoff.depth ⊆ Z.frozen.roster)
    (hFix : ∀ m i n,n<Z.cutoff.depth →
      prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)=
        (Z.branches.bank m).tgt i n) :
    let R := Z.frozen.targetRoster ∪ Z.targetTail c top
    (∀ d∈R,∀ e,d.SameOwner S P k e→e∈R) ∧
    (∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e→e∈R) ∧
    (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈R) := by
  dsimp only
  have hO := Z.frozen.targetRoster_closed gap
  have hT := Z.targetTail_closed_roles c top
  refine ⟨?_,?_,?_⟩
  · intro d hd e h
    rcases Finset.mem_union.mp hd with hD|hD
    · exact Finset.mem_union_left _ (hO.1 d hD e h)
    · exact Finset.mem_union_right _ (hT.1 d hD e h)
  · intro d hd e h
    rcases Finset.mem_union.mp hd with hD|hD
    · exact Finset.mem_union_left _ (hO.2.1 d hD e h)
    · exact (hT.2 d hD e h).elim
  · intro d hd p hp
    rcases Finset.mem_union.mp hd with hD|hD
    · exact Finset.mem_union_left _ (hO.2.2 d hD p hp)
    · obtain ⟨m,i,n,b,hn,hTop,hSide,rfl⟩ := (Z.mem_targetTail c top d).mp hD
      have hPos := Z.cutoff.separated m
      cases n with
      | zero => omega
      | succ n =>
        let Q := Z.cutoff.retarget (Z.continuation c) hFix
        obtain ⟨hR,_,hI⟩ := (Q m).parent_step i n p hp
        change p.rank.1=(Z.branches.bank m).rung i n at hR
        change p.parent (prefixRead (n+1) (S.words ((Z.branches.bank m).rank i) (n+1))
          (Z.continuation c m i))=prefixRead n (S.words ((Z.branches.bank m).rank i) n)
          (Z.continuation c m i) at hI
        change (⟨b,p.rank.1,p.parent (prefixRead (n+1)
          (S.words ((Z.branches.bank m).rank i) (n+1)) (Z.continuation c m i))⟩ :
          PrintedRawPairSource (a:=a)) ∈ Z.frozen.targetRoster ∪ Z.targetTail c top
        rw [hR,hI]
        by_cases h : n<Z.cutoff.depth
        · exact Finset.mem_union_left _ (Z.earlyTargetPrefix_mem c hPrefixes hFix m i n h b hSide)
        · exact Finset.mem_union_right _ ((Z.mem_targetTail c top _).mpr
            ⟨m,i,n,b,Nat.le_of_not_gt h,Nat.le_of_succ_le hTop,hSide,rfl⟩)

end PrintedActualOldPathSeed
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualOldPathSeed.activeTarget_closed


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000

def printedIdReindexing {a : Ordinal.{u}} (D : DiagramSpec a) : RawReindexing D where
  perm := fun _=>Equiv.refl ℕ
  paths := fun _ _ _ _ _=>Homeomorph.refl _
  parent := fun _ _ _ _=>rfl
  path := fun _ _ _ _ _ _ _=>rfl

namespace PrintedRawFiniteRead
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def reverseEnds : PrintedRawFiniteRead L S→PrintedRawFiniteRead L S
  | .base r h i j n b=>.base r h j i n b
  | .bit q r h i j u v b=>.bit q r h j i v u b
  | .path r h i j n u v=>.path r h j i n v u

theorem reverse_source (q : PrintedRawFiniteRead L S) (z : Diagram (printedDiagramSpec S)) :
    q.reverseEnds.sourceHolds z ↔ q.targetHolds z := by cases q <;> rfl

theorem reverse_target (q : PrintedRawFiniteRead L S) (z : Diagram (printedDiagramSpec S)) :
    q.reverseEnds.targetHolds z ↔ q.sourceHolds z := by cases q <;> rfl

theorem takeSourceInverse (q : PrintedRawFiniteRead L S) (F : RawReindexing (printedDiagramSpec S))
    (z : Diagram (printedDiagramSpec S)) (h : q.targetHolds (F.map z)) :
    (q.reassignSource (fun r j=>(F.perm r).symm j)).sourceHolds z := by
  let R := q.reassignSource (fun r j=>(F.perm r).symm j)
  have hm : R.reverseEnds.respectsMatch (fun r j i=>(F.perm r).symm j=i) := by
    cases q <;> simp [R,reassignSource,reverseEnds,respectsMatch]
  have hx : R.reverseEnds.sourceHolds (F.map z) :=
    (R.reverse_source _).2 ((q.reassignSource_targetHolds _ _).2 h)
  have hp := R.reverseEnds.forces_target (F.map z) (fun r j i=>(F.perm r).symm j=i) hm hx
    F.inverse (fun _ _ _ hh=>hh)
  rw [F.mapInverse z] at hp
  exact (R.reverse_target _).1 hp

end PrintedRawFiniteRead

/-- The initial finite state uses the actual temporary completion
on the ancestor-closed old roster. The selection is given by
inverse raw coordinates, not by choosing representatives from
semantic fibers. -/
theorem PrintedPacketAnchorFreeze.initialChartState
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {P : PairWindowSpec}
    {k : Rank a} {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (F : PrintedPacketAnchorFreeze S P k B hB A)
    (x : Bool→Diagram (printedDiagramSpec S)) (W : Bool→List (PrintedRawFiniteRead L S))
    (hScore : ∀ b q,q∈W b → (∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈F.targetRoster) →
      q.targetHolds ((B.installedReindex P S k b).map (x b))) :
    ∃ C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W F.targetRoster,
      C.packet=F.C := by
  let pick b (r : Rank a) (j : ℕ) := ((B.installedReindex P S k b).perm r).symm j
  refine ⟨⟨F.C,F.finite,pick,?_,?_⟩,rfl⟩
  · intro b r j hj
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hj
    rcases d with ⟨s,t,i⟩
    have hSide : s=b := by
        exact congrArg PrintedRawPairSource.side he
    have hRank : t=r := by
        exact congrArg PrintedRawPairSource.rank he
    subst b
    subst r
    have hI : (B.installedReindex P S k s).perm t i=j :=
      congrArg PrintedRawPairSource.index he
    have h : pick s t j=i := ((B.installedReindex P S k s).perm t).symm_apply_eq.mpr hI.symm
    change F.C.stableVertex P S k t s (pick s t j) j
    have st : F.C.stableVertex P S k t s i ((B.installedReindex P S k s).perm t i) :=
      F.stable ⟨s,t,i⟩ hd
    simpa only [hI,h] using st
  · intro b q hq hv
    exact q.takeSourceInverse (B.installedReindex P S k b) (x b) (hScore b q hq hv)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPacketAnchorFreeze.initialChartState


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

namespace PrintedActualOldPathSeed
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite} {z : Bool→Diagram (printedDiagramSpec S)}

theorem oldTarget_inverse_eq (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (C : TypedPairFinitePackets a) (hCZ : C.Includes Z.frozen.C)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈Z.frozen.targetRoster) :
    ((C.installedReindex P S k d.side).perm d.rank).symm d.index =
      ((B.installedReindex P S k d.side).perm d.rank).symm d.index := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
  change ((C.installedReindex P S k e.side).perm e.rank).symm
    ((B.installedReindex P S k e.side).perm e.rank e.index)=
    ((B.installedReindex P S k e.side).perm e.rank).symm
    ((B.installedReindex P S k e.side).perm e.rank e.index)
  rw [←Z.frozen.stable e he C hCZ,Equiv.symm_apply_apply]
  rw [Z.frozen.stable e he C hCZ,Equiv.symm_apply_apply]

theorem targets_of_bit_old (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (top : ℕ) (b : Bool) (q r : Rank a)
    (hr : q.1+1=r.1) (j m : ℕ)
    (hj : (⟨b,r,j⟩ : PrintedRawPairSource)∈Z.frozen.targetRoster ∪ Z.targetTail c top)
    (hm : (⟨b,q,m⟩ : PrintedRawPairSource)∈Z.frozen.targetRoster ∪ Z.targetTail c top) :
    (⟨b,r,j⟩ : PrintedRawPairSource)∈Z.frozen.targetRoster ∧
      (⟨b,q,m⟩ : PrintedRawPairSource)∈Z.frozen.targetRoster := by
  constructor
  · rcases Finset.mem_union.mp hj with h|h
    · exact h
    · exact ((Z.targetTail_not_adjacent_roster c top _ _ h hm).2 hr).elim
  · rcases Finset.mem_union.mp hm with h|h
    · exact h
    · exact ((Z.targetTail_not_adjacent_roster c top _ _ h hj).1 hr).elim

/-- Before the chronological dispatcher starts, all scores already assigned
by the old matching and its continued paths are genuinely correct. Nonpath
scores have both endpoints in the old roster, since tails have successor
ranks and are incident to neither old vertices nor one another. -/
theorem seed_after_continuations (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (hz : P.PhysicalPairCompatible S k z)
    (c : P.ExactPairChart S k)
    (hBase : ((P.selectedPayloadSplit S k Z.frozen.targetRoster) c).1 =
      ((P.selectedPayloadSplit S k Z.frozen.targetRoster)
        (temporaryChart (P:=P) (k:=k) (B:=B) (z:=z))).1)
    (hPres : ∀ b q,q∈Z.preservedTests b → q.targetHolds (P.exactChartDiagram S k b c))
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hW : ∀ b q,q∈W b → q.targetHolds (P.exactChartDiagram S k b c))
    (C : TypedPairFinitePackets a) (hC : C.facts.Finite) (hCZ : C.Includes Z.frozen.C) (top : ℕ)
    (hTop : ∀ b (r : Rank a) (hr : IsSuccLimit r.1) i j n l m,
      (.path r hr i j n l m : PrintedRawFiniteRead L S)∈W b → n≤top)
    (hInstall : ∀ m i n,n≤top → ∀ b,(m=none ∨ m=some b) →
        C.stableVertex P S k ((Z.branches.bank m).rung i n) b ((Z.branches.bank m).src i n)
          (prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i))) :
    ∃ I : PrintedActualChartFiniteState P S k z
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W
      (Z.frozen.targetRoster ∪ Z.targetTail c top),I.packet=C := by
  let pick (D : TypedPairFinitePackets a) b (r : Rank a) (j : ℕ) :=
    ((D.installedReindex P S k b).perm r).symm j
  have carryOld (b : Bool) (q : PrintedRawFiniteRead L S)
      (hq : q.targetHolds (temporary (P:=P) (k:=k) (B:=B) (z:=z) b))
      (hOld : ∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈Z.frozen.targetRoster) :
      (q.reassignSource (pick C b)).sourceHolds (z b) := by
    rw [q.reassignSource_congr_onSlots (pick C b) (pick B b)
      (fun d hd=>Z.oldTarget_inverse_eq C hCZ ⟨b,d.1,d.2⟩ (hOld d hd))]
    exact q.takeSourceInverse (B.installedReindex P S k b) (z b) hq
  refine ⟨⟨C,hC,pick C,fun b r j hj=>Z.activeTarget_stable_inverse c C hCZ top hInstall ⟨b,r,j⟩ hj,?_⟩,rfl⟩
  intro b q hq hSlots
  have hTarget := hW b q hq
  cases q with
  | base r hr i j n bit =>
    let d : PrintedRawPairSource (a:=a) := ⟨b,r,j⟩
    have hd := hSlots (r,j) (by simp [PrintedRawFiniteRead.targetSlots])
    have ho : d∈Z.frozen.targetRoster := by
      rcases Finset.mem_union.mp hd with h|h
      · exact h
      · obtain ⟨_,hS⟩ := Z.targetTail_isSuccessor c top d h
        change _+1=r.1 at hS
        exact ((ne_of_gt (add_pos_of_right (show (0 : Ordinal.{u}) < 1 by simp) _)) (hS.trans hr)).elim
    have hVal := P.selectedPayloadSplit_same_bottom S k Z.frozen.targetRoster c
      (temporaryChart (P:=P) (k:=k) (B:=B) (z:=z)) hBase b r hr j ho
    change occurrenceReadRaw printedRawReaderSpec S r (fun _=>P.exactChartDiagram S k b c)
        (.base false r hr j) =
      occurrenceReadRaw printedRawReaderSpec S r
        (fun _=>P.exactChartDiagram S k b (temporaryChart (P:=P) (k:=k) (B:=B) (z:=z)))
        (.base false r hr j) at hVal
    rw [temporaryChart_reads gap hz b] at hVal
    apply carryOld b (.base r hr i j n bit)
    · change occurrenceReadRaw printedRawReaderSpec S r (fun _=>temporary (P:=P) (k:=k) (B:=B) (z:=z) b)
        (.base false r hr j) n=bit
      exact (congrFun hVal n).symm.trans hTarget
    · intro v hv
      simp only [PrintedRawFiniteRead.targetSlots,List.mem_singleton] at hv
      rw [hv]
      exact ho
  | bit q r hr i j l m bit =>
    have hs := Z.targets_of_bit_old c top b q r hr j m
      (hSlots (r,j) (by simp [PrintedRawFiniteRead.targetSlots]))
      (hSlots (q,m) (by simp [PrintedRawFiniteRead.targetSlots]))
    have hVal := printedOldIncidentTests_complete Z.frozen.targetRoster
      (temporary (P:=P) (k:=k) (B:=B) (z:=z)) (fun b=>P.exactChartDiagram S k b c)
      (fun b q hq=>hPres b q (List.mem_append_left _ hq)) b q r hr j m hs.1 hs.2
    apply carryOld b (.bit q r hr i j l m bit)
    · exact hVal.symm.trans hTarget
    · intro v hv
      simp only [PrintedRawFiniteRead.targetSlots,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with E|E
      · rw [E]
        exact hs.1
      · rw [E]
        exact hs.2
  | path r hr i j n l m =>
    let d : PrintedRawPairSource (a:=a) := ⟨b,r,j⟩
    have hd := hSlots (r,j) (by simp [PrintedRawFiniteRead.targetSlots])
    have ho : d∈Z.frozen.targetRoster := by
      rcases Finset.mem_union.mp hd with h|h
      · exact h
      · obtain ⟨q,hS⟩ := Z.targetTail_isSuccessor c top d h
        exact (hr.succ_ne q (by simpa only [Order.succ_eq_add_one] using hS)).elim
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp ho
    rcases e with ⟨s,t,v⟩
    have hs := congrArg PrintedRawPairSource.side heq
    have ht := congrArg PrintedRawPairSource.rank heq
    change s=b at hs
    change t=r at ht
    subst s
    subst t
    have H := Z.continuedOldPath_reads hz c C hCZ top hInstall ⟨b,r,v⟩ he hr n (hTop b r hr i j n l m hq)
    have hh := congrArg PrintedRawPairSource.index heq
    change (B.installedReindex P S k b).perm r v=j at hh
    change printedOldPathValue ((C.installedReindex P S k b).map (z b)) r hr
        ((B.installedReindex P S k b).perm r v) n =
      printedOldPathValue (P.exactChartDiagram S k b c) r hr ((B.installedReindex P S k b).perm r v) n at H
    rw [hh] at H
    exact (.path r hr i j n l m : PrintedRawFiniteRead L S).takeSourceInverse
      (C.installedReindex P S k b) (z b) (H.trans hTarget)

end PrintedActualOldPathSeed
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualOldPathSeed.seed_after_continuations


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

namespace PrintedRawFiniteRead
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem withEarlierRungs_trans (x : Diagram (printedDiagramSpec S))
    (R U V : PrintedRawFiniteRead L S)
    (hU : U∈R.withEarlierRungs x) (hV : V∈U.withEarlierRungs x) :
    V∈R.withEarlierRungs x := by
  cases R with
  | base | bit =>
    simp only [withEarlierRungs,List.mem_singleton] at hU
    subst U
    exact hV
  | path r hr i j n l m =>
    simp only [withEarlierRungs,List.mem_cons,List.mem_map,List.mem_range] at hU
    rcases hU with rfl|⟨e,he,rfl⟩
    · exact hV
    · simp only [withEarlierRungs,List.mem_cons,List.mem_map,List.mem_range] at hV ⊢
      rcases hV with E|⟨f,hf,E⟩
      · exact Or.inr ⟨e,he,E.symm⟩
      · exact Or.inr ⟨f,hf.trans he,E⟩

def pathDepth : PrintedRawFiniteRead L S→ℕ
  | .path _ _ _ _ n _ _=>n
  | _=>0

theorem withEarlierRungs_pathDepth_le (x : Diagram (printedDiagramSpec S))
    (R U : PrintedRawFiniteRead L S) (h : U∈R.withEarlierRungs x) :
    U.pathDepth≤R.pathDepth := by
  cases R with
  | base | bit =>
    simp only [withEarlierRungs,List.mem_singleton] at h
    subst U
    exact le_rfl
  | path r hr i j n l m =>
    simp only [withEarlierRungs,List.mem_cons,List.mem_map,List.mem_range] at h
    rcases h with rfl|⟨e,he,rfl⟩
    · exact le_rfl
    · exact he.le

theorem pathDepth_finiteBound (W : Bool→List (PrintedRawFiniteRead L S)) :
    ∃ top, ∀ b q,q∈W b→q.pathDepth≤top := by
  let all := (W false ++ W true).map pathDepth
  refine ⟨all.sum,fun b q hq=>?_⟩
  have hm : q.pathDepth∈all := List.mem_map.mpr ⟨q,by
    cases b
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq,rfl⟩
  have bound (l : List ℕ) (j : ℕ) (hj : j∈l) : j≤l.sum := by
    induction l with
    | nil => exact (List.not_mem_nil hj).elim
    | cons n l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hj with h|h
      · omega
      · have e := ih h
        omega
  exact bound all _ hm

end PrintedRawFiniteRead

theorem printedOldIncidentTests_targetSlots {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (A : Finset (PrintedRawPairSource (a:=a)))
    (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (q : PrintedRawFiniteRead L S)
    (hq : q∈printedOldIncidentTests A z b) :
    ∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈A := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hq
  obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp h
  split_ifs at h with g
  · obtain rfl := List.mem_singleton.mp h
    intro v hv
    simp only [PrintedRawFiniteRead.targetSlots,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · have ee := g.2.1
      rcases w with ⟨s,r,j⟩
      change s=b at ee
      subst s
      exact Finset.mem_toList.mp hw
    · have ee := g.1
      rcases u with ⟨s,r,j⟩
      change s=b at ee
      subst s
      exact Finset.mem_toList.mp hu
  · exact (List.not_mem_nil h).elim

/-- An enlarged request reads the whole prefix of every requested path and
the actual bit on every comparable pair of its selected physical vertices.
The latter also permits virtual old-class ports to be read through an
already chosen representative. Neither closure introduces tests outside
the same target center. -/
theorem printedFiniteFullChronologicalRequest {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (c : P.ExactPairChart S k)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hW : ∀ b q,q∈W b→q.targetHolds (P.exactChartDiagram S k b c))
    (A : Finset (PrintedRawPairSource (a:=a)))
    (hOwn : ∀ d∈A,∀ e,d.SameOwner S P k e→e∈A)
    (hS : ∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e→e∈A)
    (hP : ∀ d∈A,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      ⟨d.side,p.rank.1,p.parent d.index⟩∈A) :
    ∃ (E : Bool→List (PrintedRawFiniteRead L S)) (R : Finset (PrintedRawPairSource (a:=a)))
      (l : List (PrintedChartSlotDemand a)),
      A⊆R ∧
      (∀ b q,q∈W b→q∈E b) ∧
      (∀ b q,q∈E b→q.targetHolds (P.exactChartDiagram S k b c)) ∧
      (∀ top, (∀ b q,q∈W b→q.pathDepth≤top) → ∀ b q,q∈E b→q.pathDepth≤top) ∧
      (∀ b q,q∈E b→∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈R) ∧
      (∀ b q,q∈printedOldIncidentTests R (fun b=>P.exactChartDiagram S k b c) b → q∈E b) ∧
      (∀ b (r : Rank a) (hr : IsSuccLimit r.1) i j n v w,
        (.path r hr i j n v w : PrintedRawFiniteRead L S)∈E b → ∀ d≤n,
        (⟨b,(scheduleLadder L r hr d).1,
          PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b c) r hr j d⟩
            : PrintedRawPairSource)∈R) ∧
      (∀ d∈R,∀ e,d.SameOwner S P k e→e∈R) ∧
      (∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e→e∈R) ∧
      (∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈R) ∧
      l.Nodup ∧ (∀ d,d∈l↔∃ e∈R,d∈PrintedChartSlotDemand.demands S P k e) ∧
      ∀ d e,d∈l→e∈l→d.priority<e.priority →
        ∃ i j : Fin l.length, i<j ∧ l.get i=d ∧ l.get j=e := by
  let x := fun b=>P.exactChartDiagram S k b c
  let core := fun b=>(W b).flatMap (PrintedRawFiniteRead.withEarlierRungs (x b))
  obtain ⟨R₀,hSlots,hO,hSingleton,hParent⟩ :=
    printedFiniteRawRequest_closure_with_forcedSingletons S P k core
  let R := A∪R₀
  let E := fun b=>core b ++ printedOldIncidentTests R x b
  obtain ⟨l,hl,hReq,hOrder⟩ := PrintedChartSlotDemand.existsChronologicalPlan S P k R
  refine ⟨E,R,l,fun _ hd=>Finset.mem_union_left _ hd,?_,?_,?_,?_,
    fun b q hq=>List.mem_append_right _ hq,?_,?_,?_,?_,hl,hReq,hOrder⟩
  · intro b q hq
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq,q.mem_withEarlierRungs (x b)⟩)
  · intro b q hq
    rcases List.mem_append.mp hq with h|h
    · obtain ⟨t,ht,hq⟩ := List.mem_flatMap.mp h
      exact t.withEarlierRungs_targetHolds (x b) (hW b t ht) q hq
    · exact printedOldIncidentTests_hold R x b q h
  · intro top hTop b q hq
    rcases List.mem_append.mp hq with h|h
    · obtain ⟨t,ht,hq⟩ := List.mem_flatMap.mp h
      exact (t.withEarlierRungs_pathDepth_le (x b) q hq).trans (hTop b t ht)
    · obtain ⟨d,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨e,_,h⟩ := List.mem_flatMap.mp h
      split_ifs at h
      · obtain rfl := List.mem_singleton.mp h
        exact Nat.zero_le _
      · exact (List.not_mem_nil h).elim
  · intro b q hq v hv
    rcases List.mem_append.mp hq with h|h
    · exact Finset.mem_union_right _ (hSlots b q h v hv)
    · exact printedOldIncidentTests_targetSlots R x b q h v hv
  · intro b r hr i j n v w hq d hd
    rcases List.mem_append.mp hq with h|h
    · let q : PrintedRawFiniteRead L S := .path r hr i j n v w
      obtain ⟨t,ht,hq⟩ := List.mem_flatMap.mp h
      obtain ⟨u,hu,hslot⟩ := PrintedRawFiniteRead.withEarlierRungs_requests_every_earlier (x b)
        r hr i j n v w d (t.withEarlierRungs_targetHolds (x b) (hW b t ht) q hq) hd
      have hcore : u∈core b := List.mem_flatMap.mpr ⟨t,ht,t.withEarlierRungs_trans _ _ _ hq hu⟩
      exact Finset.mem_union_right _ (hSlots b u hcore _ hslot)
    · obtain ⟨d,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨e,_,h⟩ := List.mem_flatMap.mp h
      split_ifs at h
      · have he := List.mem_singleton.mp h
        cases he
      · exact (List.not_mem_nil h).elim
  · intro d hd e he
    rcases Finset.mem_union.mp hd with h|h
    · exact Finset.mem_union_left _ (hOwn d h e he)
    · exact Finset.mem_union_right _ (hO d h e he)
  · intro d hd e he
    rcases Finset.mem_union.mp hd with h|h
    · exact Finset.mem_union_left _ (hS d h e he)
    · exact Finset.mem_union_right _ (hSingleton d h e he)
  · intro d hd p hp
    rcases Finset.mem_union.mp hd with h|h
    · exact Finset.mem_union_left _ (hP d h p hp)
    · exact Finset.mem_union_right _ (hParent d h p hp)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedFiniteFullChronologicalRequest


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- The same old seed, retaining the actual finite membership evidence at
the boundary. Stability of mappings alone does not assert that a chosen
boundary parent belongs to the finite roster. -/
theorem printedActualOldPathSeed_exists_with_prefixes {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PointOwnersDistinct S k z) :
    ∃ Z : PrintedActualOldPathSeed S P k gap B hB z,
      printedOldPathSourcePrefixes Z.branches.bank Z.cutoff.depth ⊆ Z.frozen.roster := by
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
  refine ⟨⟨F,Q,D,G,hAR,hNo,hOcc,hPrefix⟩,?_⟩
  intro d hd
  exact hR (Finset.mem_union_right _ hd)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualOldPathSeed_exists_with_prefixes


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

namespace PrintedActualOldPathSeed
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite} {z : Bool→Diagram (printedDiagramSpec S)}

theorem activeOld_targetRung_mem (Z : PrintedActualOldPathSeed S P k gap B hB z)
    (c : P.ExactPairChart S k) (top : ℕ)
    (hPrefixes : printedOldPathSourcePrefixes Z.branches.bank Z.cutoff.depth ⊆ Z.frozen.roster)
    (hFix : ∀ m i n,n<Z.cutoff.depth →
      prefixRead n (S.words ((Z.branches.bank m).rank i) n) (Z.continuation c m i)=
        (Z.branches.bank m).tgt i n)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈Z.frozen.targetRoster ∪ Z.targetTail c top)
    (hl : IsSuccLimit d.rank.1) (n : ℕ) (hn : n≤top) :
    (⟨d.side,(scheduleLadder L d.rank hl n).1,
      PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k d.side c) d.rank hl d.index n⟩
          : PrintedRawPairSource)∈Z.frozen.targetRoster ∪ Z.targetTail c top := by
  have ho : d∈Z.frozen.targetRoster := by
    rcases Finset.mem_union.mp hd with h|h
    · exact h
    · obtain ⟨q,hS⟩ := Z.targetTail_isSuccessor c top d h
      exact (hl.succ_ne q (by simpa only [Order.succ_eq_add_one] using hS)).elim
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ho
  let m := printedOldPathMode k e
  let K := Z.branches
  obtain ⟨i,hI⟩ := K.covers m e (Z.sourceLimit_old e he hl) hl rfl
  let M := B.installedMotion P S gap k
  let p := K.pick m i
  let hp := K.limit_pick m i
  have hSource : p.SameOwner S P k e := hI
  have hMoved : (p.motionImage M.side).SameOwner S P k (e.motionImage M.side) := by
    obtain ⟨hr,ho⟩ := hSource
    refine ⟨hr,?_⟩
    change P.vertexOwner S k p.rank p.side ((M.side p.side).perm p.rank p.index)=
      P.vertexOwner S k e.rank e.side ((M.side e.side).perm e.rank e.index)
    rw [←hr]
    apply (M.vertex p.rank p.side e.side p.index e.index).2
    rw [←hr] at ho
    exact ho
  have data := printedOldPathData_eq_of_owner P S k (fun b=>P.exactChartDiagram S k b c)
    (P.rawPairCompatible_of_chart S k c) (p.motionImage M.side) (e.motionImage M.side) hp hl hMoved
  have hk : (K.bank m).rank i=e.rank := (K.rank_eq m i).trans hSource.1
  have rk : (K.bank m).rung i n=(scheduleLadder L e.rank hl n).1 := by
    have std (r t : Rank a) (hr : IsSuccLimit r.1) (ht : IsSuccLimit t.1) (h : r=t) :
        (scheduleLadder L r hr n).1=(scheduleLadder L t ht n).1 := by subst t; rfl
    exact std _ _ _ _ hk
  have hMode : m=none ∨ m=some e.side := by
    by_cases hw : e.rank.1≤k.1
    · exact Or.inl (ite_eq_left hw)
    · exact Or.inr (ite_eq_right hw)
  let R : PrintedRawPairSource (a:=a) :=
      ⟨e.side,(K.bank m).rung i n,
        prefixRead n (S.words ((K.bank m).rank i) n) (Z.continuation c m i)⟩
  have hR : R∈Z.frozen.targetRoster ∪ Z.targetTail c top := by
    by_cases h : n<Z.cutoff.depth
    · exact Finset.mem_union_left _ (Z.earlyTargetPrefix_mem c hPrefixes hFix m i n h e.side hMode)
    · exact Finset.mem_union_right _ ((Z.mem_targetTail c top R).2
        ⟨m,i,n,e.side,le_of_not_gt h,hn,hMode,rfl⟩)
  have eqR : R=⟨e.side,(scheduleLadder L e.rank hl n).1,
      PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k e.side c) e.rank hl
        ((B.installedReindex P S k e.side).perm e.rank e.index) n⟩ := by
    change (⟨e.side,(K.bank m).rung i n,
      prefixRead n (S.words ((K.bank m).rank i) n)
        (printedOldPathData P S k (fun b=>P.exactChartDiagram S k b c) (p.motionImage M.side) hp)⟩
        : PrintedRawPairSource (a:=a))=_
    rw [data,hk,rk]
    rfl
  exact eqR ▸ hR

end PrintedActualOldPathSeed
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualOldPathSeed.activeOld_targetRung_mem


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- A paired dense requirement, reduced to a finite actual dispatcher.
The center, complete incidences, full path prefixes, physical class closure,
and initial scores are all constructed before invoking any local donor. -/
structure PrintedPairedChronologicalBlueprint {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (B : TypedPairFinitePackets a)
    (U : Set (P.ExactPairChart S k)) where
  center : P.ExactPairChart S k
  W : Bool→List (PrintedRawFiniteRead L S)
  A : Finset (PrintedRawPairSource (a:=a))
  R : Finset (PrintedRawPairSource (a:=a))
  order : List (PrintedChartSlotDemand a)
  initial : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W A
  initialIncludes : initial.packet.Includes B
  oldInRequest : A⊆R
  centerReads : ∀ b q,q∈W b→q.targetHolds (P.exactChartDiagram S k b center)
  coverReads : ∀ b q,q∈W b→∀ v∈q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈R
  allIncidences : ∀ b q,q∈printedOldIncidentTests R (fun b=>P.exactChartDiagram S k b center) b → q∈W b
  allPathRungs : ∀ b (r : Rank a) (hr : IsSuccLimit r.1) i j n v w,
    (.path r hr i j n v w : PrintedRawFiniteRead L S)∈W b → ∀ d≤n,
      (⟨b,(scheduleLadder L r hr d).1,
        PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b center) r hr j d⟩
          : PrintedRawPairSource)∈R
  oldPathRung : ∀ b (r : Rank a) (hr : IsSuccLimit r.1) i j n v w,
    (.path r hr i j n v w : PrintedRawFiniteRead L S)∈W b →
      (⟨b,r,j⟩ : PrintedRawPairSource)∈A → (⟨b,(scheduleLadder L r hr n).1,w⟩ : PrintedRawPairSource)∈A
  ownerClosed : ∀ d∈R,∀ e,d.SameOwner S P k e→e∈R
  singletonClosed : ∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e→e∈R
  parentClosed : ∀ d∈R,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
    ⟨d.side,p.rank.1,p.parent d.index⟩∈R
  oldOwnerClosed : ∀ d∈A,∀ e,d.SameOwner S P k e→e∈A
  oldSingletonClosed : ∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e→e∈A
  oldParentClosed : ∀ d∈A,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
    ⟨d.side,p.rank.1,p.parent d.index⟩∈A
  nodup : order.Nodup
  orderMem : ∀ d,d∈order↔∃ e∈R,d∈PrintedChartSlotDemand.demands S P k e
  sorted : ∀ d e,d∈order→e∈order→d.priority<e.priority →
    ∃ i j : Fin order.length, i<j ∧ order.get i=d ∧ order.get j=e
  sufficient : ∀ t,(∀ b q,q∈W b→q.targetHolds (P.exactChartDiagram S k b t))→t∈U

theorem printedPairedChronologicalBlueprint_exists {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k x)
    (hDistinct : P.PointOwnersDistinct S k x) (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) (U : Set (P.ExactPairChart S k)) (hU : IsOpen U)
    (hSections : ∀ A : Finset (PrintedRawPairSource (a:=a)),
      Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
        (((P.selectedPayloadSplit S k A) (PrintedActualOldPathSeed.temporaryChart (B:=B) (z:=x))).1,q))
          ⁻¹' U)) :
    Nonempty (PrintedPairedChronologicalBlueprint S P k x B U) := by
  obtain ⟨Z,hPrefixes⟩ := printedActualOldPathSeed_exists_with_prefixes S P k hc gap B hB x hDistinct
  obtain ⟨c,W,hBase,hPres,hW,hU',hFix⟩ := Z.exists_center hz U hU (hSections Z.frozen.targetRoster)
  obtain ⟨top,hTop⟩ := PrintedRawFiniteRead.pathDepth_finiteBound W
  obtain ⟨C,hCZ,hCf,hInstall⟩ := Z.installContinuations c hFix top
  let A := Z.frozen.targetRoster ∪ Z.targetTail c top
  obtain ⟨hO,hOne,hP⟩ := Z.activeTarget_closed c top hPrefixes hFix
  obtain ⟨E,R,l,hAR,hWE,hE,hBound,hCov,hBits,hPaths,hRO,hRS,hRP,hN,hMem,hOrder⟩ :=
    printedFiniteFullChronologicalRequest S P k c W hW A hO hOne hP
  have hEtop (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i j n v w : ℕ)
      (h : (.path r hr i j n v w : PrintedRawFiniteRead L S)∈E b) : n≤top :=
    hBound top hTop b _ h
  obtain ⟨I,hI⟩ := Z.seed_after_continuations hz c hBase hPres E hE C hCf hCZ top hEtop hInstall
  have hIB : I.packet.Includes B := by
    rw [hI]
    exact TypedPairFinitePackets.includes_trans Z.frozen.includes hCZ
  have old : ∀ b (r : Rank a) (hr : IsSuccLimit r.1) i j n v w,
      (.path r hr i j n v w : PrintedRawFiniteRead L S)∈E b →
        (⟨b,r,j⟩ : PrintedRawPairSource)∈A → (⟨b,(scheduleLadder L r hr n).1,w⟩ : PrintedRawPairSource)∈A := by
    intro b r hr i j n v w h hd
    have hR := Z.activeOld_targetRung_mem c top hPrefixes hFix ⟨b,r,j⟩ hd hr n (hEtop b r hr i j n v w h)
    have he := hE b _ h
    change PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b c) r hr j n=w at he
    change (⟨b,(scheduleLadder L r hr n).1,
      PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b c) r hr j n⟩
      : PrintedRawPairSource)∈A at hR
    simpa only [he] using hR
  exact ⟨⟨c,E,A,R,l,I,hIB,hAR,hE,hCov,hBits,hPaths,old,hRO,hRS,hRP,hO,hOne,hP,hN,hMem,hOrder,
    fun t ht=>hU' t (fun b q hq=>ht b q (hWE b q hq))⟩⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedChronologicalBlueprint_exists
