
import IUPrintedActualMasterOrdinaryScoreFamilyStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

open PrintedPairedChronologicalBlueprint PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {k : Rank a} {P : PairWindowSpec}

/-- The declarative ordinary trial below the split. The only cross-side
constraint on upper probes is equality of their real physical owners. -/
def PrintedPairPrefixExtension (x : Bool→Diagram (printedDiagramSpec S)) : Prop :=
  ∀ (r t : Rank a), r.1<k.1 → ∀ ht : r.1+1=t.1,
    ∀ (w : (scheduleNode S r).physicalParent) (base : List Bool) (path : List ℕ)
      (lower : ∀ q : Rank a,q.1+1=r.1→List (ℕ×Bool)),
      (∀ q h,((lower q h).map Prod.fst).Nodup) →
      ∀ (upper : List ((Bool×ℕ)×Bool)),
      (∀ e∈upper,∀ f∈upper,
        P.vertexOwner S k t e.1.1 e.1.2=P.vertexOwner S k t f.1.1 f.1.2 → e.2=f.2) →
      ∀ N : Finset ℕ, ∃ i∉N,
        (actualPairRankPosition S P k r false i).1=w ∧
        (∀ h : r.1=0,occurrenceReadRaw P S k x (.base false r h i)∈printedFiniteWordCylinder base) ∧
        (∀ (h : IsSuccLimit r.1) (n : ℕ) (hn : n<path.length),
          occurrenceReadRaw P S k x (.path false r h i) n=path[n]'hn) ∧
        (∀ (q : Rank a) (h : q.1+1=r.1) (e : ℕ×Bool),e∈lower q h →
          occurrenceReadRaw P S k x (.bit false q r h i e.1)=e.2) ∧
        (∀ e∈upper,occurrenceReadRaw P S k x (.bit e.1.1 r t ht e.1.2 i)=e.2)

theorem PrintedPairPrefixExtension.stage
    {X : Bool→Diagram (printedDiagramSpec S)}
    (hExt : PrintedPairPrefixExtension (S:=S) (P:=P) (k:=k) X)
    (Xcompat : P.PhysicalPairCompatible S k X)
    {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
    (letT : PrintedPairedChronologicalBlueprint S P k X B V)
    {n : ℕ} (s : letT.Stage n) (r : Rank a) (hr : r.1<k.1) (J : ℕ) :
    letT.PrefixTrial s r J := by
  let z := (P.exactChartDiagram S k · letT.center)
  let w := s.packet.prospectiveParent P S k r false J
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  let d := P.chartFromCompatible S k X
  have hX : (P.exactChartDiagram S k · d)=X := funext (P.chartFromCompatible_reads S k X Xcompat)
  have hOwn (b c : Bool) (r₀ : Rank a) (h : r₀.1<k.1) (i : ℕ) :
      P.vertexOwner S k r₀ b i=P.vertexOwner S k r₀ c i := by
    simp [PairWindowSpec.vertexOwner,h]
  let t : Rank a := ⟨r.1+1,(add_one_le_iff.mpr hr).trans_lt k.2⟩
  have ht : r.1+1=t.1 := rfl
  have htK : t.1≤k.1 := add_one_le_iff.mpr hr
  let lower (q : Rank a) (h : q.1+1=r.1) := s.lowerPorts z false q r h J
  let top (b : Bool) := (s.upperPorts z b r t ht J).map (fun e=>((b,e.1),e.2))
  let upper := top false++top true
  have hDecode (e : (Bool×ℕ)×Bool) (he : e∈upper) :
      ∃ j,(⟨e.1.1,t,j⟩ : PrintedRawPairSource (a:=a))∈letT.active n ∧
        s.pick e.1.1 t j=e.1.2 ∧ occurrenceReadRaw P S k z (.bit e.1.1 r t ht j J)=e.2 := by
    have hEach (b : Bool) (e : (Bool×ℕ)×Bool) (h : e∈top b) :
        ∃ j,(⟨e.1.1,t,j⟩ : PrintedRawPairSource (a:=a))∈letT.active n ∧
          s.pick e.1.1 t j=e.1.2 ∧ occurrenceReadRaw P S k z (.bit e.1.1 r t ht j J)=e.2 := by
      obtain ⟨q,hq,eq⟩ := (List.mem_map (f:=fun e : ℕ×Bool=>((b,e.1),e.2))).mp h
      subst e
      unfold upperPorts at hq
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp hq
      exact ⟨j,(mem_oldIndices b t j).mp (Finset.mem_toList.mp hj),
        congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    rcases List.mem_append.mp he with h|h
    · exact hEach false _ h
    · exact hEach true _ h
  have hUp : ∀ e∈upper,∀ e'∈upper,
      P.vertexOwner S k t e.1.1 e.1.2=P.vertexOwner S k t e'.1.1 e'.1.2→e.2=e'.2 := by
    intro e he e' he' eq
    obtain ⟨j,hj,hJ,hb⟩ := hDecode e he
    obtain ⟨j',hj',hJ',hb'⟩ := hDecode e' he'
    have eq' := (s.picked_vertexOwner_iff hF e.1.1 e'.1.1 t j j' hj hj').mp (hJ ▸ hJ' ▸ eq)
    exact hb.symm.trans ((P.nearby_chart_rawBit_agree_of_owners letT.center r t ht htK
      e.1.1 e'.1.1 j j' J J eq' (hOwn _ _ r hr J)).trans hb')
  let depth := ((letT.W false++letT.W true).map PrintedRawFiniteRead.readSpan).foldr max 0
  have hBound (b : Bool) (q : PrintedRawFiniteRead L S) (hq : q∈letT.W b) : q.readSpan≤depth :=
    List.map_entry_le_foldMax _ _ _ (by cases b; exact List.mem_append_left _ hq; exact List.mem_append_right _ hq)
  let bw := if h0 : r.1=0 then completeTableauWord depth (occurrenceReadRaw P S k z (.base false r h0 J)) else []
  let pw := if hh : IsSuccLimit r.1 then completeTableauWord depth (s.actualSingleReferencePath letT.center false r J hh) else []
  intro N
  obtain ⟨i,hi,hPar,hBase,hPath,hLow,hHigh⟩ := hExt r t hr ht w bw pw lower (fun q h=>s.lowerPorts_nodup z false q r h J) upper hUp N
  refine ⟨fun _=>i,hi,hPar,rfl,fun b=>⟨?_,?_,?_,?_⟩⟩
  · intro h0 src j v hW
    have hb : occurrenceReadRaw P S k X (.base false r h0 i)∈
        printedFiniteWordCylinder (completeTableauWord depth (occurrenceReadRaw P S k z (.base false r h0 J))) := by
      simpa only [bw,dite_eq_left h0] using hBase h0
    have hj : j<depth := hBound b (.base r h0 src J j v) hW
    calc
      occurrenceReadRaw P S k X (.base b r h0 i) j =
          occurrenceReadRaw P S k X (.base false r h0 i) j :=
        congrFun (by rw [←hX]; exact P.prefix_chart_payload_agree d r hr h0 b false i) j
      _ = occurrenceReadRaw P S k z (.base false r h0 J) j := completeTableauWord_reads depth _ _ hb j hj
      _ = occurrenceReadRaw P S k z (.base b r h0 J) j :=
        congrFun (P.prefix_chart_payload_agree letT.center r hr h0 false b J) j
      _ = v := letT.centerReads b _ hW
  · intro hh src m u j hW hj
    have hd : m+1≤depth := hBound b (.path r hh src J m u j) hW
    have hp (q : Fin (m+1)) :
        occurrenceReadRaw P S k X (.path b r hh i) q.1=s.actualSingleReferencePath letT.center b r J hh q.1 := by
      have ht' : q.1<pw.length := by simpa [pw,hh,completeTableauWord] using q.2.trans_le hd
      have hGet : pw[q.1]'ht'=s.actualSingleReferencePath letT.center false r J hh q.1 := by
        have GR (e : pw=completeTableauWord depth (s.actualSingleReferencePath letT.center false r J hh)) :
            pw[q.1]'ht'=s.actualSingleReferencePath letT.center false r J hh q.1 := by
          revert ht'
          rw [e]
          exact fun h=>List.getElem_ofFn h
        exact GR (by simp [pw,hh])
      have hVal : occurrenceReadRaw P S k X (.path b r hh i)=occurrenceReadRaw P S k X (.path false r hh i) := by
        rw [←hX]
        exact P.prefix_chart_path_agree d r hr hh b false i
      have hReads := hPath hh q.1 ht'
      exact (congrFun hVal q.1).trans
        (hReads.trans (hGet.trans (congrFun (s.actualSingleReferencePath_agrees_in_prefix letT.center r hr J hh false b) q.1)))
    exact (congrArg (S.words r m) (funext hp)).trans
      (s.actualSingleReferencePath_matches hF letT.center b r J hh m j hj (letT.centerReads b _ hW))
  · intro q h e he
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp he
    have hJ := (mem_oldIndices b q j).mp (Finset.mem_toList.mp hj)
    have hq : q.1<k.1 := ((lt_add_one _).trans_eq h).trans hr
    have hFalse : (⟨false,q,j⟩ : PrintedRawPairSource (a:=a))∈letT.active n :=
      (letT.active_closed n).1 _ hJ _ (PrintedRawPairSource.prefix_owner_both S P k q b false j hq)
    have hEqOwner := (s.picked_vertexOwner_iff hF b false q j j hJ hFalse).mpr (hOwn b false q hq j)
    have hPick : s.pick b q j=s.pick false q j := by
      simpa [PairWindowSpec.vertexOwner,hq] using hEqOwner
    have hScore := P.nearby_chart_rawBit_agree_of_owners letT.center q r h hr.le false b J J j j
      (hOwn false b r hr J) (hOwn false b q hq j)
    have hLow' := hLow q h _ (s.lowerPorts_mem z false q r h J j hFalse)
    change (s.pick b q j,occurrenceReadRaw P S k z (.bit b q r h J j))=e at eq
    rw [←eq]
    have hVal : occurrenceReadRaw P S k X (.bit b q r h i (s.pick b q j))=
        occurrenceReadRaw P S k X (.bit false q r h i (s.pick b q j)) := by
      let v := s.pick b q j
      change occurrenceReadRaw P S k X (.bit b q r h i v)=occurrenceReadRaw P S k X (.bit false q r h i v)
      have h₁ : (occurrenceReadRaw P S k X (.bit b q r h i v) : Bool)=
          (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit b q r h i v) : Bool) :=
        congrArg (fun Y=>(occurrenceReadRaw P S k Y (.bit b q r h i v) : Bool)) hX.symm
      have h₂ : (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit b q r h i v) : Bool)=
          (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit false q r h i v) : Bool) :=
        P.nearby_chart_rawBit_agree_of_owners d q r h hr.le b false i i v v
          (hOwn b false r hr i) (hOwn b false q hq v)
      have h₃ : (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit false q r h i v) : Bool)=
          (occurrenceReadRaw P S k X (.bit false q r h i v) : Bool) :=
        congrArg (fun Y=>(occurrenceReadRaw P S k Y (.bit false q r h i v) : Bool)) hX
      exact h₁.trans (h₂.trans h₃)
    have hMoved : occurrenceReadRaw P S k X (.bit false q r h i (s.pick b q j))=
        occurrenceReadRaw P S k z (.bit false q r h J j) := by
      rw [hPick]
      exact hLow'
    exact hVal.trans (hMoved.trans hScore)
  · intro t' ht' e he
    have hEq : t'=t := Subtype.ext (ht'.symm.trans ht)
    subst t'
    have H : ((b,e.1),e.2)∈upper := by
      have h : ((b,e.1),e.2)∈top b := List.mem_map_of_mem he
      cases b
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h
    exact hHigh _ H


end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairPrefixExtension.stage

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The source-only finite trial in the actual shared split reservoir.
The upper labels are class owners, not arbitrary chosen class members. -/
def SharedSplitFinitePrimitive {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    (X : Bool→Diagram (printedDiagramSpec S)) : Prop :=
  ∀ (w : (scheduleNode S k).physicalParent) (bw : List Bool) (pw : List ℕ)
    (lower : ∀ q : Rank a,q.1+1=k.1→List (ℕ×Bool)),
      (∀ q h,((lower q h).map Prod.fst).Nodup) →
    ∀ (upper : ∀ t : Rank a,k.1+1=t.1→List ((Bool×ℕ)×Bool)),
      (∀ t h,∀ e∈upper t h,∀ f∈upper t h,
        P.firstClassKey S k t h.symm e.1.1 e.1.2=
          P.firstClassKey S k t h.symm f.1.1 f.1.2 → e.2=f.2) →
    ∀ N : Finset ℕ, ∃ ii : Bool→ℕ,
      ii false∉N ∧ (∀ b,(actualPairRankPosition S P k k b (ii b)).1=w) ∧
      (∃ m,∀ b,(P.splitDigitRaw S k b (ii b)).1=Sum.inl m) ∧
      (∀ (b : Bool) (h0 : k.1=0),
        occurrenceReadRaw P S k X (.base b k h0 (ii b))∈printedFiniteWordCylinder bw) ∧
      (∀ (b : Bool) (hl : IsSuccLimit k.1) (n : ℕ) (hn : n<pw.length),
        occurrenceReadRaw P S k X (.path b k hl (ii b)) n=pw[n]'hn) ∧
      (∀ (q : Rank a) (h : q.1+1=k.1) (e : ℕ×Bool), e∈lower q h →
        occurrenceReadRaw P S k X (.bit false q k h (ii false) e.1)=e.2) ∧
      (∀ (t : Rank a) (h : k.1+1=t.1) (e : (Bool×ℕ)×Bool),e∈upper t h →
        occurrenceReadRaw P S k X (.bit e.1.1 k t h e.1.2 (ii e.1.1))=e.2)

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000

namespace PrintedPairedChronologicalBlueprint
open PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {k : Rank a} {P : PairWindowSpec} {X : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}

theorem sharedSplit_provides_scores
    (T : PrintedPairedChronologicalBlueprint S P k X B V)
    (gap : PrintedWidthTwo (L:=L) a) (hX : P.PhysicalPairCompatible S k X)
    (trial : SharedSplitFinitePrimitive (S:=S) (P:=P) (k:=k) X)
    {n : ℕ} (C : T.Stage n) (J : Bool→ℕ)
    (hJ : ∀ b,P.splitCommonRaw S k b (J b))
    (eJ : P.vertexOwner S k k false (J false)=P.vertexOwner S k k true (J true)) :
    T.SharedSplitTrial C J := by
  let z := (P.exactChartDiagram S k · T.center)
  let w := C.packet.prospectiveParent P S k k false (J false)
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  have eOwner (b c : Bool) : P.vertexOwner S k k b (J b)=P.vertexOwner S k k c (J c) := by
    cases b <;> cases c
    · rfl
    · exact eJ
    · exact eJ.symm
    · rfl
  let source := P.chartFromCompatible S k X
  have eSource : (P.exactChartDiagram S k · source)=X :=
    funext (P.chartFromCompatible_reads S k X hX)
  let lower (q : Rank a) (h : q.1+1=k.1) := C.lowerPorts z false q k h (J false)
  let top (t : Rank a) (h : k.1+1=t.1) (b : Bool) :=
    (C.upperPorts z b k t h (J b)).map (fun e=>((b,e.1),e.2))
  let upper (t : Rank a) (h : k.1+1=t.1) := top t h false ++ top t h true
  have hDecode (t : Rank a) (h : k.1+1=t.1) (e : (Bool×ℕ)×Bool) (he : e∈upper t h) :
      ∃ j,(⟨e.1.1,t,j⟩ : PrintedRawPairSource (a:=a))∈T.active n ∧
        C.pick e.1.1 t j=e.1.2 ∧ occurrenceReadRaw P S k z (.bit e.1.1 k t h j (J e.1.1))=e.2 := by
    have hEach (b : Bool) (e : (Bool×ℕ)×Bool) (he : e∈top t h b) :
        ∃ j,(⟨e.1.1,t,j⟩ : PrintedRawPairSource (a:=a))∈T.active n ∧
          C.pick e.1.1 t j=e.1.2 ∧ occurrenceReadRaw P S k z (.bit e.1.1 k t h j (J e.1.1))=e.2 := by
      obtain ⟨q,hq,eq⟩ := (List.mem_map (f:=fun e : ℕ×Bool=>((b,e.1),e.2))).mp he
      subst e
      unfold upperPorts at hq
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp hq
      exact ⟨j,(mem_oldIndices b t j).mp (Finset.mem_toList.mp hj),congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    rcases List.mem_append.mp he with he|he
    · exact hEach false e he
    · exact hEach true e he
  have hUp (t : Rank a) (h : k.1+1=t.1) :
      ∀ e∈upper t h,∀ f∈upper t h,
        P.firstClassKey S k t h.symm e.1.1 e.1.2=P.firstClassKey S k t h.symm f.1.1 f.1.2→e.2=f.2 := by
    intro e he f hf eq
    obtain ⟨j,hj,hJ₁,hb⟩ := hDecode t h e he
    obtain ⟨j',hj',hJ₂,hb'⟩ := hDecode t h f hf
    have E := C.equal_picked_firstClassKeys gap hF e.1.1 f.1.1 t h.symm j j' hj hj'
      (by rwa [hJ₁,hJ₂])
    exact hb.symm.trans ((P.commonSplit_chart_raw_upper_agree T.center J eOwner hJ t h.symm e.1.1 f.1.1 j j' E).trans hb')
  let depth := ((T.W false++T.W true).map PrintedRawFiniteRead.readSpan).foldr max 0
  have hBound (b : Bool) (q : PrintedRawFiniteRead L S) (hq : q∈T.W b) : q.readSpan≤depth :=
    List.map_entry_le_foldMax _ _ _ (by cases b; exact List.mem_append_left _ hq; exact List.mem_append_right _ hq)
  let ref (hl : IsSuccLimit k.1) := C.actualSingleReferencePath T.center false k (J false) hl
  have hRef (hl : IsSuccLimit k.1) (b : Bool) (l j : ℕ)
      (hOld : (⟨b,(scheduleLadder L k hl l).1,j⟩ : PrintedRawPairSource)∈T.active n)
      (hValue : prefixRead l (S.words k l) (occurrenceReadRaw P S k z (.path b k hl (J b)))=j) :
      prefixRead l (S.words k l) (ref hl)=C.pick b (scheduleLadder L k hl l).1 j := by
    let r := (scheduleLadder L k hl l).1
    let M := C.packet.installedReindex P S k false
    have e := M.inverse.path k hl (scheduleLadder L k hl) (S.words k) (scheduleShape_limit S k hl)
      (occurrenceReadRaw P S k z (.path false k hl (J false))) l
    change prefixRead l (S.words k l) (ref hl)=
      (M.perm r).symm (prefixRead l (S.words k l) (occurrenceReadRaw P S k z (.path false k hl (J false)))) at e
    have ePerm : M.perm r=(C.packet.installedReindex P S k b).perm r := by
      cases b
      · rfl
      · exact C.packet.installedReindex_prefix P S k r (scheduleLadder L k hl l).2
    rw [e,P.commonSplit_chart_raw_path_agree T.center J eOwner hl false b,hValue,ePerm]
    exact (Equiv.symm_apply_eq _).mpr (C.picked_perm_eq hF b r j hOld).symm
  let bw := if h0 : k.1=0 then completeTableauWord depth (occurrenceReadRaw P S k z (.base false k h0 (J false))) else []
  let pw := if hl : IsSuccLimit k.1 then completeTableauWord depth (ref hl) else []
  intro N
  obtain ⟨i,hi,hPar,⟨m,hD⟩,hBase,hPath,hLow,hHigh⟩ := trial w bw pw lower
    (fun q h=>C.lowerPorts_nodup z false q k h (J false)) upper hUp N
  have eI (b c : Bool) : P.vertexOwner S k k b (i b)=P.vertexOwner S k k c (i c) := by
    have hP (s : Bool) : pairRawParentKey P S k k s (i s)=(scheduleNode S k).physicalParentCode w :=
      congrArg (scheduleNode S k).physicalParentCode (hPar s)
    rw [PairWindowSpec.vertexOwner,PairWindowSpec.vertexOwner,ite_eq_right (lt_irrefl k.1),
      ite_eq_right (lt_irrefl k.1),ite_eq_left rfl,ite_eq_left rfl,hD b,hD c]
    exact congrArg (fun p=>PrintedVertexOwner.sharedSplit p m) ((hP b).trans (hP c).symm)
  refine ⟨i,hi,hPar,⟨m,hD⟩,fun b=>⟨?_,?_,?_,?_⟩⟩
  · intro h0 src j v hW
    have hB : occurrenceReadRaw P S k X (.base b k h0 (i b))∈
        printedFiniteWordCylinder (completeTableauWord depth (occurrenceReadRaw P S k z (.base false k h0 (J false)))) := by
      simpa only [bw,dite_eq_left h0] using hBase b h0
    have hj : j<depth := hBound b (.base k h0 src (J b) j v) hW
    exact (completeTableauWord_reads depth _ _ hB j hj).trans
      ((congrFun (P.commonSplit_chart_raw_base_agree T.center J eOwner h0 false b) j).trans (T.centerReads b _ hW))
  · intro hl src l u j hW hj
    have hd : l+1≤depth := hBound b (.path k hl src (J b) l u j) hW
    have hp (q : Fin (l+1)) : occurrenceReadRaw P S k X (.path b k hl (i b)) q.1=ref hl q.1 := by
      have ht' : q.1<pw.length := by simpa [pw,hl,completeTableauWord] using q.2.trans_le hd
      have hGet : pw[q.1]'ht'=ref hl q.1 := by
        have GR (e : pw=completeTableauWord depth (ref hl)) : pw[q.1]'ht'=ref hl q.1 := by
          revert ht'
          rw [e]
          exact fun h=>List.getElem_ofFn h
        exact GR (by simp [pw,hl])
      exact (hPath b hl q.1 ht').trans hGet
    exact (congrArg (S.words k l) (funext hp)).trans (hRef hl b l j hj (T.centerReads b _ hW))
  · intro q h row ha
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp ha
    have hJ' := (mem_oldIndices b q j).mp (Finset.mem_toList.mp hj)
    have hq : q.1<k.1 := (lt_add_one _).trans_eq h
    have hFalse : (⟨false,q,j⟩ : PrintedRawPairSource (a:=a))∈T.active n :=
      (T.active_closed n).1 _ hJ' _ (PrintedRawPairSource.prefix_owner_both S P k q b false j hq)
    have hOwn : P.vertexOwner S k q b j=P.vertexOwner S k q false j := by simp [PairWindowSpec.vertexOwner,hq]
    have hEqOwner := (C.picked_vertexOwner_iff hF b false q j j hJ' hFalse).mpr hOwn
    have hPick : C.pick b q j=C.pick false q j := by simpa [PairWindowSpec.vertexOwner,hq] using hEqOwner
    have hScore := P.commonSplit_chart_raw_lower_agree T.center J eOwner q h false b j
    have hLow' := hLow q h _ (C.lowerPorts_mem z false q k h (J false) j hFalse)
    change (C.pick b q j,occurrenceReadRaw P S k z (.bit b q k h (J b) j))=row at eq
    rw [←eq]
    let v := C.pick b q j
    have hVal : occurrenceReadRaw P S k X (.bit b q k h (i b) v)=
        occurrenceReadRaw P S k X (.bit false q k h (i false) v) := by
      have h₁ : (occurrenceReadRaw P S k X (.bit b q k h (i b) v) : Bool)=
          (occurrenceReadRaw P S k (P.exactChartDiagram S k · source) (.bit b q k h (i b) v) : Bool) :=
        congrArg (fun Y=>(occurrenceReadRaw P S k Y (.bit b q k h (i b) v) : Bool)) eSource.symm
      have h₂ : (occurrenceReadRaw P S k (P.exactChartDiagram S k · source) (.bit b q k h (i b) v) : Bool)=
          (occurrenceReadRaw P S k (P.exactChartDiagram S k · source) (.bit false q k h (i false) v) : Bool) :=
        P.commonSplit_chart_raw_lower_agree source i eI q h b false v
      have h₃ : (occurrenceReadRaw P S k (P.exactChartDiagram S k · source) (.bit false q k h (i false) v) : Bool)=
          (occurrenceReadRaw P S k X (.bit false q k h (i false) v) : Bool) :=
        congrArg (fun Y=>(occurrenceReadRaw P S k Y (.bit false q k h (i false) v) : Bool)) eSource
      exact h₁.trans (h₂.trans h₃)
    have hMoved : occurrenceReadRaw P S k X (.bit false q k h (i false) (C.pick b q j))=
        occurrenceReadRaw P S k z (.bit false q k h (J false) j) := by
      rw [hPick]
      exact hLow'
    exact hVal.trans (hMoved.trans hScore)
  · intro t ht e he
    have H : ((b,e.1),e.2)∈top t ht b := List.mem_map_of_mem he
    have E : ((b,e.1),e.2)∈upper t ht := by
      cases b
      · exact List.mem_append_left _ H
      · exact List.mem_append_right _ H
    exact hHigh t ht _ E

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.sharedSplit_provides_scores
