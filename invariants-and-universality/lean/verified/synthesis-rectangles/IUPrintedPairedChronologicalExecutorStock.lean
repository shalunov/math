import IUPrintedPairedChronologicalBlueprintStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def firedBefore (l : List (PrintedChartSlotDemand a)) (n : ℕ) (d : PrintedChartSlotDemand a) : Prop :=
  ∃ i : Fin l.length,i.val<n ∧ l.get i=d

theorem firedBefore_of_priority {l : List (PrintedChartSlotDemand a)} (hN : l.Nodup)
    (hOrder : ∀ d e,d∈l→e∈l→d.priority<e.priority →
      ∃ i j : Fin l.length, i<j ∧ l.get i=d ∧ l.get j=e)
    {n : ℕ} {d e : PrintedChartSlotDemand a}
    (hd : d∈l) (he : firedBefore l n e) (h : d.priority<e.priority) :
    firedBefore l n d := by
  obtain ⟨j,hj,eJ⟩ := he
  obtain ⟨i,j',hli,ei,ej'⟩ := hOrder d e hd (List.mem_iff_get.mpr ⟨j,eJ⟩) h
  have ee : j'=j := hN.injective_get (ej'.trans eJ.symm)
  subst j'
  exact ⟨i,lt_trans hli hj,ei⟩

def placedThrough (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a)) (n : ℕ) : Finset (PrintedRawPairSource (a:=a)) :=
  B∪(R.filter fun d=>firedBefore l n (principal S P k d))

theorem placedThrough_closedRungs
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a)) (hN : l.Nodup)
    (hRoster : ∀ d,d∈l↔∃ e∈R,d∈demands S P k e)
    (hOrder : ∀ d e,d∈l→e∈l→d.priority<e.priority →
      ∃ i j : Fin l.length, i<j ∧ l.get i=d ∧ l.get j=e)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hR : ∀ b Q,Q∈W b→∀ v∈Q.targetSlots,(⟨b,v.1,v.2⟩ : PrintedRawPairSource)∈R)
    (hOld : ∀ b r hr i j n u v,
      (PrintedRawFiniteRead.path r hr i j n u v : PrintedRawFiniteRead L S)∈W b →
      (⟨b,r,j⟩ : PrintedRawPairSource)∈B →
      (⟨b,(scheduleLadder L r hr n).1,v⟩ : PrintedRawPairSource)∈B)
    (N : ℕ) (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i j n u v : ℕ)
    (hQ : (PrintedRawFiniteRead.path r hr i j n u v : PrintedRawFiniteRead L S)∈W b)
    (hHead : (⟨b,r,j⟩ : PrintedRawPairSource)∈placedThrough S P k R B l N) :
    (⟨b,(scheduleLadder L r hr n).1,v⟩ : PrintedRawPairSource)∈placedThrough S P k R B l N := by
  rcases Finset.mem_union.mp hHead with hB|hHead
  · exact Finset.mem_union.mpr (Or.inl (hOld b r hr i j n u v hQ hB))
  · have hD := (Finset.mem_filter.mp hHead).2
    let e : PrintedRawPairSource := ⟨b,(scheduleLadder L r hr n).1,v⟩
    have hE : e∈R := hR b _ hQ (_,_) (by simp [PrintedRawFiniteRead.targetSlots])
    have he := (hRoster _).mpr ⟨e,hE,principal_mem S P k e⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨hE,firedBefore_of_priority hN hOrder he hD (rung_before_limit P S k r hr b v j n)⟩))

theorem placedThrough_closedParents
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a)) (hN : l.Nodup)
    (hRoster : ∀ d,d∈l↔∃ e∈R,d∈demands S P k e)
    (hOrder : ∀ d e,d∈l→e∈l→d.priority<e.priority →
      ∃ i j : Fin l.length, i<j ∧ l.get i=d ∧ l.get j=e)
    (hNew : ∀ e∈R,∀ p : ParentSpec e.rank,(scheduleNode S e.rank).parent=some p →
      (⟨e.side,p.rank.1,p.parent e.index⟩ : PrintedRawPairSource)∈R)
    (hOld : ∀ e∈B,∀ p : ParentSpec e.rank,(scheduleNode S e.rank).parent=some p →
      (⟨e.side,p.rank.1,p.parent e.index⟩ : PrintedRawPairSource)∈B)
    (N : ℕ) (e : PrintedRawPairSource (a:=a))
    (he : e∈placedThrough S P k R B l N) (p : ParentSpec e.rank)
    (hp : (scheduleNode S e.rank).parent=some p) :
    (⟨e.side,p.rank.1,p.parent e.index⟩ : PrintedRawPairSource)∈placedThrough S P k R B l N := by
  rcases Finset.mem_union.mp he with hB|he
  · exact Finset.mem_union.mpr (Or.inl (hOld e hB p hp))
  · obtain ⟨he,hD⟩ := Finset.mem_filter.mp he
    let f : PrintedRawPairSource := ⟨e.side,p.rank.1,p.parent e.index⟩
    have hf : f∈R := hNew e he p hp
    have hF := (hRoster _).mpr ⟨f,hf,principal_mem S P k f⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨hf,firedBefore_of_priority hN hOrder hF hD
        (principal_before_at_lower_rank S P k f e p.rank.2)⟩))

end PrintedChartSlotDemand
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.placedThrough_closedRungs
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.placedThrough_closedParents


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem firedBefore_succ {l : List (PrintedChartSlotDemand a)} {n : ℕ}
    (hn : n<l.length) (d : PrintedChartSlotDemand a) :
    firedBefore l (n+1) d ↔ firedBefore l n d ∨ l.get ⟨n,hn⟩=d := by
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases h' : i.val<n
    · exact Or.inl ⟨i,h',h⟩
    · have e₀ : i.val=n := by omega
      have e : i = ⟨n,hn⟩ := Fin.ext e₀
      exact Or.inr (e ▸ h)
  · rintro (⟨i,hi,h⟩|h)
    · exact ⟨i,hi.trans (Nat.lt_succ_self n),h⟩
    · exact ⟨⟨n,hn⟩,Nat.lt_succ_self n,h⟩

theorem placedThrough_succ_eq
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a)) (n : ℕ) (hn : n<l.length) :
    placedThrough S P k R B l (n+1) =
      placedThrough S P k R B l n ∪ R.filter (fun d=>principal S P k d=l.get ⟨n,hn⟩) := by
  ext d
  simp only [placedThrough,Finset.mem_union,Finset.mem_filter,firedBefore_succ hn]
  tauto

theorem justPlaced_rank
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a)) (n : ℕ) (hn : n<l.length)
    (d : PrintedRawPairSource (a:=a))
    (hNew : d∈placedThrough S P k R B l (n+1))
    (hOld : d∉placedThrough S P k R B l n) :
    d.rank=(l.get ⟨n,hn⟩).rank := by
  rw [placedThrough_succ_eq S P k R B l n hn] at hNew
  rcases Finset.mem_union.mp hNew with he|he
  · exact (hOld he).elim
  · exact (principal_rank S P k d).symm.trans (congrArg rank (Finset.mem_filter.mp he).2)

theorem placedThrough_step_mono
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a)) (n : ℕ) (hn : n<l.length) :
    placedThrough S P k R B l n ⊆ placedThrough S P k R B l (n+1) := by
  rw [placedThrough_succ_eq S P k R B l n hn]
  exact Finset.subset_union_left

/-- Every newly full incidence observation has one old endpoint.
A class action may freely include a forced singleton, since that
action still introduces physical slots of just one rank. -/
theorem newlyComplete_bit_one_old
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a)) (n : ℕ) (hn : n<l.length)
    (b : Bool) (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ)
    (hU : (⟨b,r,i⟩ : PrintedRawPairSource)∈placedThrough S P k R B l (n+1))
    (hL : (⟨b,q,j⟩ : PrintedRawPairSource)∈placedThrough S P k R B l (n+1))
    (hNew : ¬((⟨b,r,i⟩ : PrintedRawPairSource)∈placedThrough S P k R B l n ∧
       (⟨b,q,j⟩ : PrintedRawPairSource)∈placedThrough S P k R B l n)) :
    (((⟨b,r,i⟩ : PrintedRawPairSource)∉placedThrough S P k R B l n) ∧
       ((⟨b,q,j⟩ : PrintedRawPairSource)∈placedThrough S P k R B l n)) ∨
    (((⟨b,r,i⟩ : PrintedRawPairSource)∈placedThrough S P k R B l n) ∧
       ((⟨b,q,j⟩ : PrintedRawPairSource)∉placedThrough S P k R B l n)) := by
  by_cases hu : (⟨b,r,i⟩ : PrintedRawPairSource)∈placedThrough S P k R B l n
  · exact Or.inr ⟨hu,fun hl=>hNew ⟨hu,hl⟩⟩
  · apply Or.inl
    refine ⟨hu,?_⟩
    by_contra! hl
    have e₁ := justPlaced_rank S P k R B l n hn ⟨b,r,i⟩ hU hu
    have e₂ := justPlaced_rank S P k R B l n hn ⟨b,q,j⟩ hL hl
    have e := congrArg Subtype.val (e₂.trans e₁.symm)
    exact (lt_add_one q.1).ne (e.trans h.symm)

theorem placedThrough_all
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (R B : Finset (PrintedRawPairSource (a:=a)))
    (l : List (PrintedChartSlotDemand a))
    (covered : ∀ v∈R, principal S P k v∈l) :
    placedThrough S P k R B l l.length=B∪R := by
  ext d
  simp only [placedThrough,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (h|⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact Or.inl h
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp (covered d h)
      exact Or.inr ⟨h,⟨i,i.2,hi⟩⟩

end PrintedChartSlotDemand
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.newlyComplete_bit_one_old


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem principal_sameOwner (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d e : PrintedRawPairSource (a:=a)) (h : d.SameOwner S P k e) :
    principal S P k d=principal S P k e := by
  by_cases hr : d.rank.1=k.1+1
  · rw [PrintedRawPairSource.sameOwner_atFirst_eq S P k hr h]
  · have he : e.rank.1≠k.1+1 := by
      rw [←h.1]
      exact hr
    unfold principal
    rw [dite_eq_right (fun H=>hr H.1),dite_eq_right (fun H=>he H.1)]
    exact congrArg₂ vertex h.1 h.2

theorem forcedSingleton_principal_le (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (d e : PrintedRawPairSource (a:=a)) (h : d.ForcedFirstSingleton S P k e) :
    (principal S P k e).priority≤(principal S P k d).priority := by
  obtain ⟨hd,he,hs,hKey⟩ := h
  have hRank : d.rank=e.rank := Subtype.ext (hd.trans he.symm)
  have eq : firstDemand S P k d hd=firstDemand S P k e he := congrArg₂ first hRank hKey
  unfold principal
  rw [dite_eq_left ⟨he,hs⟩]
  by_cases hD : (!(P.privatePart d.side))=true
  · rw [dite_eq_left ⟨hd,hD⟩,eq]
  · rw [dite_eq_right (fun h=>hD h.2),←eq]
    change toLex (d.rank.1,0)≤toLex (d.rank.1,1)
    apply le_of_lt
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inr ⟨rfl,Nat.zero_lt_one⟩

end PrintedChartSlotDemand

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

def active (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ) :
    Finset (PrintedRawPairSource (a:=a)) :=
  placedThrough S P k T.R T.A T.order n

theorem principal_mem_order (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈T.R) :
    principal S P k d∈T.order :=
  (T.orderMem _).mpr ⟨d,hd,principal_mem S P k d⟩

theorem firedBefore_lt_of_priority (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (d e : PrintedChartSlotDemand a) (hd : d∈T.order) (i : Fin T.order.length)
    (he : T.order.get i=e) (h : d.priority<e.priority) :
    firedBefore T.order i.1 d := by
  obtain ⟨j,l,hjl,hj,hl⟩ := T.sorted d e hd (List.mem_iff_get.mpr ⟨i,he⟩) h
  have hli : l=i := T.nodup.injective_get (hl.trans he.symm)
  exact ⟨j,hli ▸ hjl,hj⟩

theorem active_of_earlier_rank (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (d : PrintedRawPairSource (a:=a)) (hd : d∈T.R) (n : Fin T.order.length)
    (hr : d.rank.1<(T.order.get n).rank.1) : d∈T.active n.1 := by
  have hp : (principal S P k d).priority<(T.order.get n).priority := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    rw [principal_rank]
    exact hr
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,
    T.firedBefore_lt_of_priority _ _ (T.principal_mem_order d hd) n rfl hp⟩)

theorem active_before (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ)
    (d e : PrintedRawPairSource (a:=a)) (hd : d∈T.active n) (he : e∈T.R)
    (h : (principal S P k e).priority<(principal S P k d).priority) (hA : d∉T.A) :
    e∈T.active n := by
  rcases Finset.mem_union.mp hd with hh|hh
  · exact (hA hh).elim
  · obtain ⟨_,i,hi,hI⟩ := Finset.mem_filter.mp hh
    obtain ⟨j,hj,hJ⟩ := T.firedBefore_lt_of_priority _ _ (T.principal_mem_order e he) i hI h
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,j,hj.trans hi,hJ⟩)

theorem active_path_rungs (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ)
    (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i j m u v : ℕ)
    (h : (.path r hr i j m u v : PrintedRawFiniteRead L S)∈T.W b)
    (hd : (⟨b,r,j⟩ : PrintedRawPairSource)∈T.active n) :
    (⟨b,(scheduleLadder L r hr m).1,v⟩ : PrintedRawPairSource)∈T.active n := by
  by_cases hOld : (⟨b,r,j⟩ : PrintedRawPairSource)∈T.A
  · exact Finset.mem_union_left _ (T.oldPathRung b r hr i j m u v h hOld)
  have he := T.allPathRungs b r hr i j m u v h m le_rfl
  have hval := T.centerReads b _ h
  change PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b T.center) r hr j m=v at hval
  rw [hval] at he
  exact T.active_before n ⟨b,r,j⟩ ⟨b,(scheduleLadder L r hr m).1,v⟩ hd he
    (rung_before_limit P S k r hr b v j m) hOld

theorem active_closed (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ) :
    (∀ d∈T.active n,∀ e,d.SameOwner S P k e → e∈T.active n) ∧
    (∀ d∈T.active n,∀ e,d.ForcedFirstSingleton S P k e → e∈T.active n) ∧
    (∀ d∈T.active n,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      ⟨d.side,p.rank.1,p.parent d.index⟩∈T.active n) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd e he
    rcases Finset.mem_union.mp hd with h|h
    · exact Finset.mem_union_left _ (T.oldOwnerClosed d h e he)
    · obtain ⟨hR,hp⟩ := Finset.mem_filter.mp h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨T.ownerClosed d hR e he,
        principal_sameOwner S P k d e he ▸ hp⟩)
  · intro d hd e he
    rcases Finset.mem_union.mp hd with h|h
    · exact Finset.mem_union_left _ (T.oldSingletonClosed d h e he)
    · obtain ⟨hR,hp⟩ := Finset.mem_filter.mp h
      have hER := T.singletonClosed d hR e he
      by_cases he' : principal S P k e=principal S P k d
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hER,he'.symm ▸ hp⟩)
      · have hNe : (principal S P k e).priority≠(principal S P k d).priority := by
          have hD := he
          obtain ⟨hr,hre,hs,hK⟩ := hD
          have hRank : d.rank=e.rank := Subtype.ext (hr.trans hre.symm)
          by_cases hS : (!(P.privatePart d.side))=true
          · exfalso
            apply he'
            unfold principal
            rw [dite_eq_left ⟨hre,hs⟩,dite_eq_left ⟨hr,hS⟩]
            exact (congrArg₂ first hRank hK).symm
          · intro bad
            unfold principal at bad
            rw [dite_eq_left ⟨hre,hs⟩,dite_eq_right (fun hh=>hS hh.2)] at bad
            exact Nat.zero_ne_one (congrArg (fun q=>(ofLex q).2) bad)
        obtain ⟨i,hi,hI⟩ := hp
        obtain ⟨j,hj,hJ⟩ := T.firedBefore_lt_of_priority _ _ (T.principal_mem_order e hER) i hI
          (lt_of_le_of_ne (forcedSingleton_principal_le S P k d e he) hNe)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hER,j,hj.trans hi,hJ⟩)
  · intro d hd p hp
    rcases Finset.mem_union.mp hd with h|h
    · exact Finset.mem_union_left _ (T.oldParentClosed d h p hp)
    · obtain ⟨hR,i,hi,hI⟩ := Finset.mem_filter.mp h
      let e : PrintedRawPairSource (a:=a) := ⟨d.side,p.rank.1,p.parent d.index⟩
      have hER := T.parentClosed d hR p hp
      obtain ⟨j,hj,hJ⟩ := T.firedBefore_lt_of_priority _ _ (T.principal_mem_order e hER) i hI
        (principal_before_at_lower_rank S P k e d p.rank.2)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hER,j,hj.trans hi,hJ⟩)

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.active_closed
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.active_path_rungs

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedRawFirstClassSlot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind P.occurs b) (i : ℕ) : ℕ :=
  (actualPairRankPosition S P k r b).symm
    (w,(printedChildAtFirst P k r b hr).symm ⟨K,i,printedFirstRepresentative P b K⟩)

theorem printedRawFirstClassSlot_class {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind P.occurs b) (i : ℕ) :
    P.firstClassKey S k r hr b (printedRawFirstClassSlot S P k r hr b w K i)=
      ((scheduleNode S r).physicalParentCode w,K.1,i) := by
  let E := actualPairRankPosition S P k r b
  let C := printedChildAtFirst P k r b hr
  let m : FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) b :=
    ⟨K,i,printedFirstRepresentative P b K⟩
  have hP : E (printedRawFirstClassSlot S P k r hr b w K i)=(w,C.symm m) :=
    E.apply_symm_apply _
  have hd : P.classDigitRaw S k r hr b (printedRawFirstClassSlot S P k r hr b w K i)=m := by
    change C (E _).2=m
    rw [hP,Equiv.apply_symm_apply]
  unfold PairWindowSpec.firstClassKey
  rw [hd]
  exact Prod.ext (congrArg (fun p : (scheduleNode S r).physicalParent × (P.childAt k r b).Digit =>
    (scheduleNode S r).physicalParentCode p.1) hP) rfl

end
end InvariantsUniversality.Chapter4.Interval


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The actual split entails at least one private side. Hence a
new class has at most one compelled physical singleton across
the two diagrams, even when it is a two-sided class. -/
theorem PairWindowSpec.compelledSide_unique
    (P : PairWindowSpec) {s t : Bool}
    (hs : (!(P.privatePart s))=true) (ht : (!(P.privatePart t))=true) : s=t := by
  have fs : P.privatePart s=false := by
    cases he : P.privatePart s <;> simp_all
  have ft : P.privatePart t=false := by
    cases he : P.privatePart t <;> simp_all
  cases s <;> cases t
  · rfl
  · rcases P.distinct with h|h
    · exact (Bool.false_ne_true (fs.symm.trans h)).elim
    · exact (Bool.false_ne_true (ft.symm.trans h)).elim
  · rcases P.distinct with h|h
    · exact (Bool.false_ne_true (ft.symm.trans h)).elim
    · exact (Bool.false_ne_true (fs.symm.trans h)).elim
  · rfl

/-- A representative side of a new class may always be chosen
so that any forced singleton to be placed lies on that side.
Otherwise the class remains a virtual endpoint on both sides.
This uses no representative identity on an infinite side. -/
theorem PairWindowSpec.chooseFirstClassActionSide
    (P : PairWindowSpec) (K : SplitClassKind)
    (h : ∃ s,K.incident s=true) :
    ∃ s,K.incident s=true ∧
      ∀ t,K.incident t=true→(!(P.privatePart t))=true→s=t := by
  by_cases H : ∃ t,K.incident t=true ∧ (!(P.privatePart t))=true
  · obtain ⟨t,ht,hs⟩ := H
    exact ⟨t,ht,fun u _ hu => P.compelledSide_unique hs hu⟩
  · obtain ⟨s,hs⟩ := h
    exact ⟨s,hs,fun t ht hT=>(H ⟨t,ht,hT⟩).elim⟩

theorem PrintedRawPairSource.compelledClassMember_side
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a) (P : PairWindowSpec)
    (k : Rank a) (d e : PrintedRawPairSource (a:=a))
    (h : d.ForcedFirstSingleton S P k e)
    (i : (!(P.privatePart d.side))=true) : d.side=e.side :=
  P.compelledSide_unique i h.2.2.1

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.chooseFirstClassActionSide



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem first_mem_demands_iff (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (key : PrintedFirstClassKey) (d : PrintedRawPairSource (a:=a)) :
    .first r key∈demands S P k d ↔
      ∃ hr : d.rank.1=k.1+1,d.rank=r ∧ P.firstClassKey S k d.rank hr d.side d.index=key := by
  by_cases hd : d.rank.1=k.1+1
  · by_cases hS : (!(P.privatePart d.side))=true
    · simp [demands,principal,hd,hS,firstDemand,eq_comm]
    · simp [demands,principal,hd,hS,firstDemand,eq_comm]
  · by_cases hE : d.rank.1=k.1+2 ∧ P.extra d.side=true
    · simp [demands,principal,hE,extraDemand]
    · simp [demands,principal,hd,hE]

theorem canonicalFirstFiber (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+1) (A : Finset (PrintedRawPairSource (a:=a)))
    (hA : ∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e→e∈A)
    (key : PrintedFirstClassKey) (hReq : ∃ d∈A,.first r key∈demands S P k d) :
    ∃ (s : Bool) (j : ℕ), (⟨s,r,j⟩ : PrintedRawPairSource)∈A ∧
      P.firstClassKey S k r hr s j=key ∧
      A.filter (fun d=>principal S P k d=.first r key)=
        if (!(P.privatePart s))=true then {⟨s,r,j⟩} else ∅ := by
  obtain ⟨d,hd,hD⟩ := hReq
  obtain ⟨hD',hRank,hKey⟩ := (first_mem_demands_iff S P k r key d).mp hD
  rcases d with ⟨t,q,i⟩
  change q=r at hRank
  subst q
  let K₀ := (P.classDigitRaw S k r hr t i).1
  have pick : ∃ (s : Bool) (j : ℕ),
      (⟨s,r,j⟩ : PrintedRawPairSource)∈A ∧ P.firstClassKey S k r hr s j=key ∧
      ∀ b,K₀.1.incident b=true → (!(P.privatePart b))=true → s=b := by
    by_cases h : ∃ b,K₀.1.incident b=true ∧ (!(P.privatePart b))=true
    · obtain ⟨s,hSide,hSingleton⟩ := P.chooseFirstClassActionSide K₀.1 ⟨t,K₀.2.2⟩
      have hs : (!(P.privatePart s))=true := by
        obtain ⟨b,hb,hB⟩ := h
        have e := hSingleton b hb hB
        rw [e]
        exact hB
      let w := (actualPairRankPosition S P k r t i).1
      let K : ActiveClassKind P.occurs s := ⟨K₀.1,K₀.2.1,hSide⟩
      let j := printedRawFirstClassSlot S P k r hr s w K
        (P.firstClassKey S k r hr t i).2.2
      have hj := printedRawFirstClassSlot_class S P k r hr s w K
        (P.firstClassKey S k r hr t i).2.2
      have Eq : P.firstClassKey S k r hr s j=P.firstClassKey S k r hr t i := hj
      exact ⟨s,j,hA ⟨t,r,i⟩ hd ⟨s,r,j⟩ ⟨hr,hr,hs,Eq.symm⟩,Eq.trans hKey,hSingleton⟩
    · exact ⟨t,i,hd,hKey,fun b hb hB=>(h ⟨b,hb,hB⟩).elim⟩
  obtain ⟨s,j,hj,hJ,hSingleton⟩ := pick
  refine ⟨s,j,hj,hJ,?_⟩
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hE,he⟩
    obtain ⟨heR,heS⟩ : e.rank.1=k.1+1 ∧ (!(P.privatePart e.side))=true := by
      by_contra h
      unfold principal at he
      rw [dite_eq_right h] at he
      cases he
    unfold principal at he
    rw [dite_eq_left ⟨heR,heS⟩] at he
    have heR' : e.rank=r := congrArg rank he
    rcases e with ⟨b,e,l⟩
    change e=r at heR'
    subst e
    have heK : P.firstClassKey S k r hr b l=key := (first.inj he).2
    have hK : (P.classDigitRaw S k r hr b l).1.1=K₀.1 :=
      (congrArg (fun w : PrintedFirstClassKey=>w.2.1) (heK.trans hKey.symm))
    have hInc₀ := (P.classDigitRaw S k r hr b l).1.2.2
    rw [hK] at hInc₀
    have hb := hSingleton b hInc₀ heS
    subst b
    rw [ite_eq_left heS]
    have hI := (P.firstClassKey_singleton_injective S k r hr s heS) (heK.trans hJ.symm)
    simp only [Finset.mem_singleton]
    exact congrArg (fun n=>(⟨s,r,n⟩ : PrintedRawPairSource)) hI
  · by_cases h : (!(P.privatePart s))=true
    · rw [ite_eq_left h]
      intro he
      obtain rfl := Finset.mem_singleton.mp he
      refine ⟨hj,?_⟩
      unfold principal
      rw [dite_eq_left ⟨hr,h⟩]
      exact congrArg (first r) hJ
    · rw [ite_eq_right h]
      exact fun h=>(Finset.notMem_empty _ h).elim

end PrintedChartSlotDemand
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedChartSlotDemand.canonicalFirstFiber




namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem fired_rank_le_current (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (d : PrintedChartSlotDemand a) (h : firedBefore T.order n.1 d) :
    d.rank.1≤(T.order.get n).rank.1 := by
  obtain ⟨i,hi,hI⟩ := h
  by_contra hn
  have hp : (T.order.get n).priority<d.priority := by
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inl (lt_of_not_ge hn)
  obtain ⟨j,hj,hJ⟩ := T.firedBefore_lt_of_priority _ _
    (List.mem_iff_get.mpr ⟨n,rfl⟩) i hI hp
  have hJI := T.nodup.injective_get hJ
  have hlt : n.1 < i.1 := hJI ▸ hj
  omega

theorem mem_active_iff_of_lower (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (d : PrintedRawPairSource (a:=a))
    (h : d.rank.1<(T.order.get n).rank.1) :
    d∈T.active (n.1+1) ↔ d∈T.active n.1 := by
  constructor
  · intro hd
    by_contra hNo
    have he := justPlaced_rank S P k T.R T.A T.order n.1 n.2 d hd hNo
    exact h.ne (congrArg Subtype.val he)
  · intro h
    exact placedThrough_step_mono S P k T.R T.A T.order n.1 n.2 h

theorem class_before_member_at (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (d : PrintedRawPairSource (a:=a)) (hd : d∈T.R)
    (hn : T.order.get n=principal S P k d) :
    (∀ h : d.rank.1=k.1+1, (!P.privatePart d.side)=false →
      firedBefore T.order n.1 (firstDemand S P k d h)) ∧
    (∀ h : d.rank.1=k.1+2, ∀ hb : P.extra d.side=true,
      firedBefore T.order n.1 (extraDemand S P k d h hb)) := by
  constructor
  · intro h hs
    have hm : firstDemand S P k d h∈T.order := by
      apply (T.orderMem _).mpr
      refine ⟨d,hd,?_⟩
      simp [demands,h]
    exact T.firedBefore_lt_of_priority _ _ hm n hn (firstMember_class_first S P k d h hs)
  · intro h hb
    have hm : extraDemand S P k d h hb∈T.order := by
      apply (T.orderMem _).mpr
      refine ⟨d,hd,?_⟩
      simp [demands,h,hb]
    exact T.firedBefore_lt_of_priority _ _ hm n hn (extraMember_class_first S P k d h hb)

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.fired_rank_le_current
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.class_before_member_at


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem PairWindowSpec.sharedSplit_has_side_alias {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (s t : Bool) (i : ℕ)
    (h : P.splitCommonRaw S k s i) :
    ∃ j,P.splitCommonRaw S k t j ∧ P.vertexOwner S k k t j=P.vertexOwner S k k s i := by
  obtain ⟨d,hd⟩ := h
  let X := (actualPairRankPosition S P k k s i).1
  let e : (P.childAt k k t).Digit ≃ SplitChildDigit (P.privatePart t) :=
    Equiv.cast (congrArg PairChildSpec.Digit
      (show P.childAt k k t = .split (P.privatePart t) by simp [PairWindowSpec.childAt]))
  let j := (actualPairRankPosition S P k k t).symm (X,e.symm ⟨.inl d,trivial⟩)
  have hPair := (actualPairRankPosition S P k k t).apply_symm_apply
    (X,e.symm ⟨Sum.inl d,trivial⟩)
  have hP := congrArg Prod.fst hPair
  have hJ : (P.splitDigitRaw S k t j).1=.inl d := by
    have he := congrArg (fun u=> (e u.2).1) hPair
    change (P.splitDigitRaw S k t j).1=(e (e.symm ⟨Sum.inl d,trivial⟩)).1 at he
    simpa only [Equiv.apply_symm_apply] using he
  refine ⟨j,⟨d,hJ⟩,?_⟩
  have hPar : (actualPairRankPosition S P k k t j).1 = X := hP
  rw [vertexOwner,ite_eq_right (lt_irrefl _),ite_eq_left rfl,hJ,vertexOwner,
    ite_eq_right (lt_irrefl _),ite_eq_left rfl,hd,hPar]

theorem PairWindowSpec.firstCommon_read_alias {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : k.1+1=r.1)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (s t : Bool) (i j u v : ℕ)
    (hI : P.firstClassKey S k r hr.symm s i=P.firstClassKey S k r hr.symm t u)
    (hL : P.vertexOwner S k k s j=P.vertexOwner S k k t v)
    (hS : P.splitCommonRaw S k s j) (hT : P.splitCommonRaw S k t v) :
    occurrenceReadRaw P S k z (.bit s k r hr i j)=occurrenceReadRaw P S k z (.bit t k r hr u v) := by
  have he : P.occurrenceOwner S k (.bit s k r hr i j)=P.occurrenceOwner S k (.bit t k r hr u v) := by
    simp only [occurrenceOwner,printedPairEdgeMode,dite_eq_left hr.symm,bitOwner,
      ite_eq_left hS,ite_eq_left hT,hI,hL]
  exact hz _ _ he

/-- A first-class record carries the lower common scores across every
actual side and across every member of its fixed class. No infinite-side
representative is required to be already physically matched. -/
theorem PrintedActualChartFiniteState.firstClassMemo_on_every_side
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (gap : PrintedWidthTwo (L:=L) a)
    (hX : P.PhysicalPairCompatible S k x)
    (hA : ∀ d∈A,∀ e,d.SameOwner S P k e→e∈A)
    (c : P.ExactPairChart S k) (r : Rank a) (hr : k.1+1=r.1)
    (s : Bool) (I J : ℕ)
    (hMemo : ∀ j,(⟨s,k,j⟩ : PrintedRawPairSource)∈A → P.splitCommonRaw S k s j →
      occurrenceReadRaw P S k x (.bit s k r hr I (B.pick s k j)) =
        occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b c) (.bit s k r hr J j))
    (t : Bool) (u v : ℕ)
    (hI : P.firstClassKey S k r hr.symm s I=P.firstClassKey S k r hr.symm t u)
    (hJ : P.firstClassKey S k r hr.symm s J=P.firstClassKey S k r hr.symm t v)
    (n : ℕ) (hn : (⟨t,k,n⟩ : PrintedRawPairSource)∈A) (hCom : P.splitCommonRaw S k t n) :
    occurrenceReadRaw P S k x (.bit t k r hr u (B.pick t k n)) =
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b c) (.bit t k r hr v n) := by
  obtain ⟨m,hm,ho⟩ := P.sharedSplit_has_side_alias S k t s n hCom
  have hM : (⟨s,k,m⟩ : PrintedRawPairSource)∈A := hA ⟨t,k,n⟩ hn ⟨s,k,m⟩ ⟨rfl,ho.symm⟩
  let C := B.packet
  let M := C.installedMotion P S gap k
  have hS := B.placed s k m hM C (fun _=>Finset.Subset.refl _)
  have hT := B.placed t k n hn C (fun _=>Finset.Subset.refl _)
  change (M.side s).perm k (B.pick s k m)=m at hS
  change (M.side t).perm k (B.pick t k n)=n at hT
  have hL := (M.vertex k s t (B.pick s k m) (B.pick t k n)).1 (by rwa [hS,hT])
  have hpS := (M.split s (B.pick s k m)).1 (by rwa [hS])
  have hpT := (M.split t (B.pick t k n)).1 (by rwa [hT])
  exact (P.firstCommon_read_alias S k r hr x hX s t I (B.pick s k m) u (B.pick t k n)
    hI hL hpS hpT).symm.trans
      ((hMemo m hM hm).trans (P.firstCommon_read_alias S k r hr _ (P.rawPairCompatible_of_chart S k c)
        s t J m v n hJ ho hm hCom))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.firstClassMemo_on_every_side



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

namespace PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem active_subset (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ) :
    T.active n ⊆ T.R := by
  intro d hd
  rcases Finset.mem_union.mp hd with h|h
  · exact T.oldInRequest h
  · exact (Finset.mem_filter.mp h).1

/-- Matched physical representatives of old virtual classes provide all
current scores, even when the lower endpoint was just matched. The closed
roster is only used for cross-side aliases in the next theorem. -/
theorem matched_incident (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) T.W (T.active n))
    (b : Bool) (q r : Rank a) (hr : q.1+1=r.1) (j m : ℕ)
    (hJ : (⟨b,r,j⟩ : PrintedRawPairSource)∈T.active n)
    (hM : (⟨b,q,m⟩ : PrintedRawPairSource)∈T.active n) :
    occurrenceReadRaw P S k x (.bit b q r hr (C.pick b r j) (C.pick b q m)) =
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b T.center) (.bit b q r hr j m) := by
  let w := fun b=>P.exactChartDiagram S k b T.center
  let t : PrintedRawFiniteRead L S := .bit q r hr j j m m (printedOldBitValue (w b) q r hr j m)
  have ht : t∈printedOldIncidentTests T.R w b := by
    apply List.mem_flatMap.mpr
    refine ⟨⟨b,q,m⟩,Finset.mem_toList.mpr (T.active_subset n hM),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨⟨b,r,j⟩,Finset.mem_toList.mpr (T.active_subset n hJ),?_⟩
    rw [dite_eq_left ⟨rfl,rfl,hr⟩]
    exact List.mem_cons_self
  have H := C.scores b t (T.allIncidences b t ht) ?_
  · exact H
  · intro v hv
    simp only [t,PrintedRawFiniteRead.targetSlots,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact hJ
    · exact hM

theorem matched_representative_firstMemo (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) T.W (T.active n))
    (gap : PrintedWidthTwo (L:=L) a) (hx : P.PhysicalPairCompatible S k x)
    (r : Rank a) (hr : k.1+1=r.1) (s : Bool) (J : ℕ)
    (hJ : (⟨s,r,J⟩ : PrintedRawPairSource)∈T.active n)
    (b : Bool) (u v : ℕ)
    (hI : P.firstClassKey S k r hr.symm s (C.pick s r J)=P.firstClassKey S k r hr.symm b u)
    (hV : P.firstClassKey S k r hr.symm s J=P.firstClassKey S k r hr.symm b v)
    (m : ℕ) (hM : (⟨b,k,m⟩ : PrintedRawPairSource)∈T.active n) (hW : P.splitCommonRaw S k b m) :
    occurrenceReadRaw P S k x (.bit b k r hr u (C.pick b k m)) =
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b T.center) (.bit b k r hr v m) :=
  C.firstClassMemo_on_every_side gap hx (T.active_closed n).1 T.center r hr s (C.pick s r J) J
    (fun j hj _=>T.matched_incident n C s k r hr J j hJ hj) b u v hI hV m hM hW

end PrintedPairedChronologicalBlueprint

theorem PairWindowSpec.extraCommon_read_alias {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k q r : Rank a)
    (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (i u j : ℕ)
    (hI : P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb u)
    (hJ : (P.classDigitRaw S k q hq b j).1.1=.twoSided) :
    occurrenceReadRaw P S k z (.bit b q r h i j)=occurrenceReadRaw P S k z (.bit b q r h u j) := by
  have hn : r.1≠k.1+1 := by
    rw [hr,←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one (k.1+1)).ne.symm
  have hGate : P.extra b=true ∧ (P.classDigitRaw S k q hq b j).1.1=.twoSided := ⟨hb,hJ⟩
  have he : P.occurrenceOwner S k (.bit b q r h i j)=P.occurrenceOwner S k (.bit b q r h u j) := by
    simp only [occurrenceOwner,printedPairEdgeMode,dite_eq_right hn,dite_eq_left hr,bitOwner,
      dite_eq_left hGate,hI]
  exact hz _ _ he

namespace PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem matched_representative_extraMemo (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : ℕ)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) T.W (T.active n))
    (gap : PrintedWidthTwo (L:=L) a) (hx : P.PhysicalPairCompatible S k x)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (b : Bool) (hb : P.extra b=true)
    (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.active n)
    (u v : ℕ) (hI : P.extraClassKey S k r hr b hb (C.pick b r J)=P.extraClassKey S k r hr b hb u)
    (hV : P.extraClassKey S k r hr b hb J=P.extraClassKey S k r hr b hb v)
    (m : ℕ) (hM : (⟨b,q,m⟩ : PrintedRawPairSource)∈T.active n)
    (hW : (P.classDigitRaw S k q hq b m).1.1=.twoSided) :
    occurrenceReadRaw P S k x (.bit b q r h u (C.pick b q m)) =
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b T.center) (.bit b q r h v m) := by
  let M := C.packet.installedMotion P S gap k
  have hs := C.placed b q m hM C.packet (fun _=>Finset.Subset.refl _)
  change (M.side b).perm q (C.pick b q m)=m at hs
  have hSource := (M.twoSided q hq b (C.pick b q m)).1 (by rwa [hs])
  exact (P.extraCommon_read_alias S k q r h hq hr b hb x hx _ _ _ hI hSource).symm.trans
    ((T.matched_incident n C b q r h J m hJ hM).trans
      (P.extraCommon_read_alias S k q r h hq hr b hb _
        (P.rawPairCompatible_of_chart S k T.center) _ _ _ hV hW))

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.matched_representative_firstMemo
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.matched_representative_extraMemo


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

namespace PrintedActualChartFiniteState

variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    {x : Bool→Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A D : Finset (PrintedRawPairSource (a:=a))}

theorem pick_persists
    (B : PrintedActualChartFiniteState P S k x F W A)
    (C : PrintedActualChartFiniteState P S k x F W D)
    (hCB : C.packet.Includes B.packet)
    (b : Bool) (r : Rank a) (i : ℕ)
    (hA : (⟨b,r,i⟩ : PrintedRawPairSource (a:=a))∈A)
    (hD : (⟨b,r,i⟩ : PrintedRawPairSource (a:=a))∈D) :
    C.pick b r i=B.pick b r i :=
  B.picked_eq_of_retained_packet C.packet hCB b r i _ hA (C.placed b r i hD)

/-- The already-read common part of a new class only needs a
memo on old lower endpoints. Once this lower rank has passed
there are no new lower demands, and each old pick is forced by
its exact cell facts. -/
theorem first_lower_memo_persists
    (B : PrintedActualChartFiniteState P S k x F W A)
    (C : PrintedActualChartFiniteState P S k x F W D)
    (hCB : C.packet.Includes B.packet)
    (b : Bool) (r : Rank a) (hr : k.1+1=r.1) (i j : ℕ)
    (z : Bool→Diagram (printedDiagramSpec S))
    (sameLow : ∀ n,(⟨b,k,n⟩ : PrintedRawPairSource (a:=a))∈D →
      (⟨b,k,n⟩ : PrintedRawPairSource (a:=a))∈A)
    (memo : ∀ n,(⟨b,k,n⟩ : PrintedRawPairSource (a:=a))∈A → P.splitCommonRaw S k b n →
      occurrenceReadRaw P S k x (.bit b k r hr i (B.pick b k n)) =
        occurrenceReadRaw P S k z (.bit b k r hr j n)) :
    ∀ n,(⟨b,k,n⟩ : PrintedRawPairSource (a:=a))∈D → P.splitCommonRaw S k b n →
      occurrenceReadRaw P S k x (.bit b k r hr i (C.pick b k n)) =
        occurrenceReadRaw P S k z (.bit b k r hr j n) := by
  intro n hn hc
  rw [B.pick_persists C hCB b k n (sameLow n hn) hn]
  exact memo n (sameLow n hn) hc

theorem extra_lower_memo_persists
    (B : PrintedActualChartFiniteState P S k x F W A)
    (C : PrintedActualChartFiniteState P S k x F W D)
    (hCB : C.packet.Includes B.packet)
    (b : Bool) (q r : Rank a) (hq : q.1=k.1+1) (hr : q.1+1=r.1) (i j : ℕ)
    (z : Bool→Diagram (printedDiagramSpec S))
    (sameLow : ∀ n,(⟨b,q,n⟩ : PrintedRawPairSource (a:=a))∈D →
      (⟨b,q,n⟩ : PrintedRawPairSource (a:=a))∈A)
    (memo : ∀ n,(⟨b,q,n⟩ : PrintedRawPairSource (a:=a))∈A →
      (P.classDigitRaw S k q hq b n).1.1=.twoSided →
      occurrenceReadRaw P S k x (.bit b q r hr i (B.pick b q n)) =
        occurrenceReadRaw P S k z (.bit b q r hr j n)) :
    ∀ n,(⟨b,q,n⟩ : PrintedRawPairSource (a:=a))∈D →
      (P.classDigitRaw S k q hq b n).1.1=.twoSided →
      occurrenceReadRaw P S k x (.bit b q r hr i (C.pick b q n)) =
        occurrenceReadRaw P S k z (.bit b q r hr j n) := by
  intro n hn hc
  rw [B.pick_persists C hCB b q n (sameLow n hn) hn]
  exact memo n (sameLow n hn) hc

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.first_lower_memo_persists
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.extra_lower_memo_persists


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

abbrev Stage (T : PrintedPairedChronologicalBlueprint S P k x B U) (n : ℕ) :=
  PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) T.W (T.active n)

structure FirstMemo (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (r : Rank a) (key : PrintedFirstClassKey) where
  hr : r.1=k.1+1
  s : Bool
  i : ℕ
  j : ℕ
  targetKey : P.firstClassKey S k r hr s j=key
  held : C.packet.stableFirstClass P S k r hr s i key
  scores : ∀ m,(⟨s,k,m⟩ : PrintedRawPairSource)∈T.active n → P.splitCommonRaw S k s m →
    occurrenceReadRaw P S k x (.bit s k r hr.symm i (C.pick s k m)) =
      occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b T.center) (.bit s k r hr.symm j m)

structure ExtraMemo (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (r : Rank a) (s : Bool) (key : PrintedExtraClassKey) where
  q : Rank a
  hq : q.1=k.1+1
  hr : r.1=k.1+2
  hqr : q.1+1=r.1
  hs : P.extra s=true
  i : ℕ
  j : ℕ
  targetKey : P.extraClassKey S k r hr s hs j=key
  held : C.packet.stableExtraClass P S k r hr s hs i key
  scores : ∀ m,(⟨s,q,m⟩ : PrintedRawPairSource)∈T.active n →
    (P.classDigitRaw S k q hq s m).1.1=.twoSided →
      occurrenceReadRaw P S k x (.bit s q r hqr i (C.pick s q m)) =
        occurrenceReadRaw P S k (fun b=>P.exactChartDiagram S k b T.center) (.bit s q r hqr j m)

def FirstMemo.advance (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (D : T.Stage (n.1+1))
    (hDC : D.packet.Includes C.packet) (r : Rank a) (key : PrintedFirstClassKey)
    (M : T.FirstMemo C r key) (hRank : r.1≤(T.order.get n).rank.1) :
    T.FirstMemo D r key where
  hr := M.hr
  s := M.s
  i := M.i
  j := M.j
  targetKey := M.targetKey
  held := fun E hE=>M.held E (TypedPairFinitePackets.includes_trans hDC hE)
  scores := C.first_lower_memo_persists D hDC M.s r M.hr.symm M.i M.j _
    (fun j hj=>(T.mem_active_iff_of_lower n ⟨M.s,k,j⟩ ((lt_add_one k.1).trans_eq M.hr.symm |>.trans_le hRank)).1 hj)
    M.scores

def ExtraMemo.advance (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (D : T.Stage (n.1+1))
    (hDC : D.packet.Includes C.packet) (r : Rank a) (b : Bool) (key : PrintedExtraClassKey)
    (M : T.ExtraMemo C r b key) (hRank : r.1≤(T.order.get n).rank.1) :
    T.ExtraMemo D r b key where
  q := M.q
  hq := M.hq
  hr := M.hr
  hqr := M.hqr
  hs := M.hs
  i := M.i
  j := M.j
  targetKey := M.targetKey
  held := fun E hE=>M.held E (TypedPairFinitePackets.includes_trans hDC hE)
  scores := C.extra_lower_memo_persists D hDC b M.q r M.hq M.hqr M.i M.j _
    (fun j hj=>(T.mem_active_iff_of_lower n ⟨b,M.q,j⟩ ((lt_add_one M.q.1).trans_eq M.hqr |>.trans_le hRank)).1 hj)
    M.scores

/-- The registry remembers virtual class scores, not their dummy members.
Both the stored lower coordinates and their physical selections are
unchanged by all later actions. -/
structure Registry (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ} (C : T.Stage n) : Prop where
  first : ∀ r key,firedBefore T.order n (.first r key) → Nonempty (T.FirstMemo C r key)
  extra : ∀ r b key,firedBefore T.order n (.extra r b key) → Nonempty (T.ExtraMemo C r b key)

theorem Registry.zero (T : PrintedPairedChronologicalBlueprint S P k x B U) (C : T.Stage 0) :
    T.Registry C := by
  have hf (d : PrintedChartSlotDemand a) : ¬firedBefore T.order 0 d := by
    rintro ⟨i,hi,_⟩
    exact (Nat.not_lt_zero i.1 hi)
  exact ⟨fun r j h=>(hf (.first r j) h).elim,fun r b j h=>(hf (.extra r b j) h).elim⟩

theorem Registry.advance (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (D : T.Stage (n.1+1))
    (M : T.Registry C) (hDC : D.packet.Includes C.packet)
    (freshFirst : ∀ r key,T.order.get n=.first r key → Nonempty (T.FirstMemo D r key))
    (freshExtra : ∀ r b key,T.order.get n=.extra r b key → Nonempty (T.ExtraMemo D r b key)) :
    T.Registry D := by
  constructor
  · intro r key h
    rcases (firedBefore_succ n.2 _).1 h with hOld|hNew
    · obtain ⟨F⟩ := M.first r key hOld
      exact ⟨F.advance T n C D hDC r key (T.fired_rank_le_current n _ hOld)⟩
    · exact freshFirst r key hNew
  · intro r b key h
    rcases (firedBefore_succ n.2 _).1 h with hOld|hNew
    · obtain ⟨F⟩ := M.extra r b key hOld
      exact ⟨F.advance T n C D hDC r b key (T.fired_rank_le_current n _ hOld)⟩
    · exact freshExtra r b key hNew

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.Registry.advance


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

@[simp] theorem printedIdReindexing_map {a : Ordinal.{u}} (D : DiagramSpec a) (x : Diagram D) :
    (printedIdReindexing D).map x=x := by
  funext r i
  change (printedIdReindexing D).entry r (D.shape r) rfl (x r i)=x r i
  have h (s : Shape r) (e : D.shape r=s) (z : s.Entry) :
      (printedIdReindexing D).entry r s e z=z := by
    cases s <;> rfl
  exact h _ _ _

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- Exact remaining local execution interface. The vertex branch can
recover already fired virtual class memos, while class branches must
implement the actual placement and supply its common lower scores. -/
structure LocalActions (T : PrintedPairedChronologicalBlueprint S P k x B U) : Prop where
  vertex : ∀ n : Fin T.order.length,∀ C : T.Stage n.1,T.Registry C →
    ∀ r key,T.order.get n=.vertex r key →
      ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet
  first : ∀ n : Fin T.order.length,∀ C : T.Stage n.1,T.Registry C →
    ∀ r key,T.order.get n=.first r key →
      ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet ∧ Nonempty (T.FirstMemo D r key)
  extra : ∀ n : Fin T.order.length,∀ C : T.Stage n.1,T.Registry C →
    ∀ r b key,T.order.get n=.extra r b key →
      ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet ∧ Nonempty (T.ExtraMemo D r b key)

theorem LocalActions.step (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (A : T.LocalActions) (n : Fin T.order.length) (C : T.Stage n.1) (M : T.Registry C) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet ∧ T.Registry D := by
  cases h : T.order.get n with
  | vertex r key =>
    obtain ⟨D,hD⟩ := A.vertex n C M r key h
    refine ⟨D,hD,M.advance T n C D hD ?_ ?_⟩
    · intro _ _ he
      rw [h] at he
      cases he
    · intro _ _ _ he
      rw [h] at he
      cases he
  | first r key =>
    obtain ⟨D,hD,hM⟩ := A.first n C M r key h
    refine ⟨D,hD,M.advance T n C D hD ?_ ?_⟩
    · intro r' key' he
      rw [h] at he
      cases he
      exact hM
    · intro _ _ _ he
      rw [h] at he
      cases he
  | extra r b key =>
    obtain ⟨D,hD,hM⟩ := A.extra n C M r b key h
    refine ⟨D,hD,M.advance T n C D hD ?_ ?_⟩
    · intro _ _ he
      rw [h] at he
      cases he
    · intro r' b' key' he
      rw [h] at he
      cases he
      exact hM

theorem active_zero (T : PrintedPairedChronologicalBlueprint S P k x B U) : T.active 0=T.A := by
  ext d
  simp only [active,placedThrough,Finset.mem_union,Finset.mem_filter]
  have hf : ¬firedBefore T.order 0 (principal S P k d) := by
    rintro ⟨i,hi,_⟩
    exact (Nat.not_lt_zero i.1 hi)
  simp only [hf,and_false,or_false]

theorem active_end (T : PrintedPairedChronologicalBlueprint S P k x B U) : T.active T.order.length=T.R := by
  unfold active
  rw [placedThrough_all S P k T.R T.A T.order (fun d hd=>T.principal_mem_order d hd),
    Finset.union_eq_right.mpr T.oldInRequest]

theorem LocalActions.execute (T : PrintedPairedChronologicalBlueprint S P k x B U) (A : T.LocalActions)
    (gap : PrintedWidthTwo (L:=L) a) (hz : P.PhysicalPairCompatible S k x) :
    ∃ C : PrintedFiniteTypedPacket (a:=a), C.1.Includes B ∧ P.testsFromFiniteStage S k x U C.1 := by
  let liftStage {D E : Finset (PrintedRawPairSource (a:=a))} (h : D=E)
      (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) T.W D) :
      PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) T.W E := h ▸ C
  have packetEq {D E : Finset (PrintedRawPairSource (a:=a))} (h : D=E)
      (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) T.W D) :
      (liftStage h C).packet=C.packet := by subst E; rfl
  have run (n : ℕ) (hn : n≤T.order.length) : ∃ C : T.Stage n,C.packet.Includes B ∧ T.Registry C := by
    induction n with
    | zero =>
      let C : T.Stage 0 := liftStage T.active_zero.symm T.initial
      exact ⟨C,(packetEq T.active_zero.symm T.initial).symm ▸ T.initialIncludes,Registry.zero T C⟩
    | succ n ih =>
      have hLt : n<T.order.length := hn
      obtain ⟨C,hC,hM⟩ := ih hLt.le
      obtain ⟨D,hD,hN⟩ := A.step T ⟨n,hLt⟩ C hM
      exact ⟨D,TypedPairFinitePackets.includes_trans hC hD,hN⟩
  obtain ⟨C,hC,_⟩ := run T.order.length le_rfl
  let E := liftStage T.active_end C
  have hE : E.packet.Includes B := by
    rw [show E.packet=C.packet from packetEq T.active_end C]
    exact hC
  refine ⟨⟨E.packet,E.finite⟩,hE,?_⟩
  have hc : P.PhysicalPairCompatible S k
      (fun b=>(printedIdReindexing (printedDiagramSpec S)).map (x b)) := by simpa only [printedIdReindexing_map] using hz
  have h := E.certifies gap hc U T.coverReads T.sufficient
  simpa only [printedIdReindexing_map] using h

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.LocalActions.execute
