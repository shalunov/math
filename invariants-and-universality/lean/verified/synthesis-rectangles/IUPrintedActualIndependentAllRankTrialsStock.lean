import IUPrintedActualIndependentSplitVertexStock
import IUPrintedActualIndependentFirstVertexStock
import IUPrintedActualIndependentExtraVertexStock

import IUPrintedIndependentOrdinaryBaseFused
import IUPrintedActualPrefixVertexTrialsStock
import IUPrintedActualNextOrdinaryVertexTrialsStock
import IUPrintedMasterChartReadbackStock
universe u
 

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace IndependentMatching
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
open CommonMiddleWindow

theorem descendFiniteProbes {X Y : Type*} (A : List X) (f : X→Y) (v : X→Bool)
    (h : ∀ x∈A,∀ y∈A,f x=f y→v x=v y) :
    ∃ (F : Finset Y) (w : F→Bool),∀ x∈A,∃ hx : f x∈F,w ⟨f x,hx⟩=v x := by
  let F := A.toFinset.image f
  have H (y : F) : ∃ x ∈ A, f x=y.1 := by
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp y.2
    exact ⟨x,List.mem_toFinset.mp hx,he⟩
  refine ⟨F,fun y=>v (H y).choose,fun x hx=>?_⟩
  have hF : f x∈F := Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩
  exact ⟨hF,h _ (H ⟨f x,hF⟩).choose_spec.1 x hx (H ⟨f x,hF⟩).choose_spec.2⟩

def completePayloadWord (p : List (ℕ×Bool)) : List Bool :=
  List.ofFn (n:=(p.map Prod.fst).foldr max 0+1) (fun i=>if h : ∃ b,(i.1,b)∈p then h.choose else false)

theorem completePayloadWord_reads (p : List (ℕ×Bool)) (x : ℕ×Bool) (hx : x∈p)
    (hc : ∀ q∈p,∀ q'∈p,q.1=q'.1→q.2=q'.2) :
    ∃ i : Fin (completePayloadWord p).length, i.1=x.1 ∧ (completePayloadWord p)[i]=x.2 := by
  have hb (x : ℕ) (h : x∈p.map Prod.fst) : x≤(p.map Prod.fst).foldr max 0 := by
    generalize (p.map Prod.fst)=Q at *
    induction Q with
    | nil => simp at h
    | cons y Q ih =>
      rcases List.mem_cons.mp h with rfl|hh
      · exact le_max_left _ _
      · exact (ih hh).trans (le_max_right _ _)
  have ht : x.1<(completePayloadWord p).length := by
    change x.1<(List.ofFn (n:=(p.map Prod.fst).foldr max 0+1) _).length
    rw [List.length_ofFn]
    exact lt_of_le_of_lt (hb _ (List.mem_map_of_mem hx)) (Nat.lt_succ_self _)
  refine ⟨⟨x.1,ht⟩,rfl,?_⟩
  let W : Fin ((p.map Prod.fst).foldr max 0+1)→Bool :=
    fun i=>if h : ∃ b,(i.1,b)∈p then h.choose else false
  have hi : x.1 < (List.ofFn W).length := ht
  have e := List.getElem_ofFn (f:=W) hi
  have h : ∃ b,(x.1,b)∈p := ⟨x.2,hx⟩
  exact e.trans ((dite_eq_left h).trans (hc _ h.choose_spec _ hx rfl))

def actualIndependent (A : ActualMasterBank U S k) : IndependentPairData (printedDiagramSpec S) k.1 :=
  independentEndpointView A.readFields.actualAmalgam

theorem masterIndependent_rawBit (A : ActualMasterBank U S k) (b : Bool)
    (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ) :
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k (actualIndependent A)) (.bit b q r h i j)=
    A.readFields.bits.atSite q r h (b,b,i,j) := by
  change occurrenceReadRaw (U.endpointPair b) S k (allRead S k (actualIndependent A)) (.bit b q r h i j)=_
  have hB := A.independent_read_side b
  change allRead S k (actualIndependent A) b=A.adjacentDiagram b b at hB
  exact (congrArg (fun x=>occurrenceReadRaw (U.endpointPair b) S k (fun _=>x)
      (.bit b q r h i j)) hB).trans (A.adjacent_rawBit q r h b b i j)

theorem masterIndependent_rawPayload (A : ActualMasterBank U S k) (b : Bool)
    (r : Rank a) (h : r.1=0) (i : ℕ) :
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k (actualIndependent A)) (.base b r h i)=
    A.readFields.payload r h (Quot.mk _ (b,b,i)) := by
  change occurrenceReadRaw (U.endpointPair b) S k (allRead S k (actualIndependent A)) (.base b r h i)=_
  have hB := A.independent_read_side b
  change allRead S k (actualIndependent A) b=A.adjacentDiagram b b at hB
  exact (congrArg (fun x=>occurrenceReadRaw (U.endpointPair b) S k (fun _=>x)
      (.base b r h i)) hB).trans (A.adjacent_rawPayload r h b b i)

theorem masterIndependent_rawPath (A : ActualMasterBank U S k) (b : Bool)
    (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ) :
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k (actualIndependent A)) (.path b r h i)=
    A.readFields.rawPath r h b b i := by
  change occurrenceReadRaw (U.endpointPair b) S k (allRead S k (actualIndependent A)) (.path b r h i)=_
  have hB := A.independent_read_side b
  change allRead S k (actualIndependent A) b=A.adjacentDiagram b b at hB
  refine (congrArg (fun x=>occurrenceReadRaw (U.endpointPair b) S k (fun _=>x)
      (.path b r h i)) hB).trans ((A.adjacent_rawPath r h b b i).trans ?_)
  cases b <;> rfl

def selectedPathWord (r : Rank a) (l : List ℕ) : Option (OrdinaryPathWord r) :=
  if h : IsSuccLimit r.1 then some (⟨h⟩,l) else none

def selectedPayloadWord (r : Rank a) (l : List (ℕ×Bool)) : Option (PrefixPayloadWord r) :=
  if h : r.1=0 then some (⟨h⟩,completePayloadWord l) else none

theorem rawPortKey_eq_of_coincides {r : Rank a} {b : Bool} (h : k.1≤r.1)
    {lo : List (LowerPort r)} {hi : List (UpperPort r)}
    (hLo : ∀ q∈lo,activeAt k r b q.2.1)
    (hHi : ∀ q∈hi,activeAt k r b q.2.1) :
    (∀ x∈lo,∀ y∈lo,(x.1,x.2.2.1)=(y.1,y.2.2.1) → x.key k=y.key k) ∧
    (∀ x∈hi,∀ y∈hi,(x.1,x.2.2.1)=(y.1,y.2.2.1) → x.key k=y.key k) := by
  constructor
  · intro x hx y hy e
    have ex := (hLo x hx).resolve_right (not_lt_of_ge h)
    have ey := (hLo y hy).resolve_right (not_lt_of_ge h)
    unfold LowerPort.key
    rw [ex,ey,congrArg (fun z : OrdinaryIncoming r×ℕ => z.1.1) e,
      (show x.2.2.1=y.2.2.1 from congrArg Prod.snd e)]
  · intro x hx y hy e
    have ex := (hHi x hx).resolve_right (not_lt_of_ge h)
    have ey := (hHi y hy).resolve_right (not_lt_of_ge h)
    unfold UpperPort.key
    rw [ex,ey,congrArg (fun z : OrdinaryOutgoing r×ℕ => z.1.1) e,
      (show x.2.2.1=y.2.2.1 from congrArg Prod.snd e)]

end IndependentMatching
end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace IndependentMatching
open CommonMiddleWindow
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

def OrdinaryTrialsAt (p : IndependentPairData (printedDiagramSpec S) k.1) (r : Rank a) (b : Bool) : Prop :=
    ∀ (parent : ℕ) (avoid : Finset ℕ)
      (lo : List (LowerPort r)) (hi : List (UpperPort r))
      (payload : List (ℕ×Bool)) (pref : List ℕ),
      (∀ q∈lo,activeAt k r b q.2.1) →
      (∀ q∈hi,activeAt k r b q.2.1) →
      (∀ q∈lo,∀ q'∈lo, q.key k=q'.key k → q.2.2.2=q'.2.2.2) →
      (∀ q∈hi,∀ q'∈hi, q.key k=q'.key k → q.2.2.2=q'.2.2.2) →
      (∀ q∈payload,∀ q'∈payload,q.1=q'.1→q.2=q'.2) →
      ∃ i∉avoid,
        (∀ par : ParentSpec r,(scheduleNode S r).parent=some par→par.parent i=parent) ∧
        (∀ q∈lo, occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
          (.bit q.2.1 q.1.1 r q.1.2 i q.2.2.1)=q.2.2.2) ∧
        (∀ q∈hi, occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
          (.bit q.2.1 r q.1.1 q.1.2 q.2.2.1 i)=q.2.2.2) ∧
        (∀ (hr : r.1=0) q, q∈payload →
          (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p) (.base b r hr i)) q.1=q.2) ∧
        (∀ (hr : IsSuccLimit r.1) n (hn : n<pref.length),
          (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p) (.path b r hr i)) n=pref[n]'hn)

def PhysicalOrdinaryTrialsAt (A : ActualMasterBank U S k) (r : Rank a) (b : Bool) : Prop :=
  ∀ (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r)
     (B : Option (PrefixPayloadWord r)) (avoid : Finset ℕ),
   ∃ i∉avoid, (scheduleNode S r).parentSlot i=p ∧ U.OrdinaryVertexRealizes S k A b b F i ∧
      ∀ w : B.toFinset,A.readFields.payload r w.1.1.down (Quot.mk _ (b,b,i))∈prefixPayloadCylinder w.1.2

theorem find_the_physical_parent (r : Rank a) (j : ℕ) :
    ∃ p : (scheduleNode S r).physicalParent,
      ∀ par : ParentSpec r,(scheduleNode S r).parent=some par→(scheduleNode S r).physicalParentCode p=j := by
  cases h : scheduleNode S r with
  | plain =>
    refine ⟨(),?_⟩
    intro par hp
    contradiction
  | first =>
    refine ⟨(),?_⟩
    intro par hp
    contradiction
  | later =>
    exact ⟨j,fun _ _=>rfl⟩

theorem physicalOrdinaryTrialsAt_to_actualIndependent (A : ActualMasterBank U S k) (r : Rank a)
    (b : Bool) (hr : k.1≤r.1) (H : PhysicalOrdinaryTrialsAt A r b) :
    OrdinaryTrialsAt (actualIndependent A) r b := by
  intro p avoid lo hi payload pref hLo hHi hC1 hC2 hP
  let f (x : LowerPort r) := (x.1,x.2.2.1)
  let g (x : UpperPort r) := (x.1,x.2.2.1)
  obtain ⟨Fl,vl,hFl⟩ := descendFiniteProbes lo f (fun x=>x.2.2.2)
    (fun x hx y hy e=>hC1 x hx y hy ((rawPortKey_eq_of_coincides hr hLo hHi).1 x hx y hy e))
  obtain ⟨Fu,vu,hFu⟩ := descendFiniteProbes hi g (fun x=>x.2.2.2)
    (fun x hx y hy e=>hC2 x hx y hy ((rawPortKey_eq_of_coincides hr hLo hHi).2 x hx y hy e))
  let F : OrdinaryVertexPattern r := ⟨Fl,vl,Fu,vu,selectedPathWord r pref⟩
  let B := selectedPayloadWord r payload
  obtain ⟨p',hp⟩ := find_the_physical_parent (S:=S) r p
  obtain ⟨i,hI,hParent,⟨hLower,hUpper,hPath⟩,hPayload⟩ := H p' F B avoid
  refine ⟨i,hI,?_,?_,?_,?_,?_⟩
  · intro par hp'
    rw [←NodeChart.parentSlot_isParent _ hp',hParent,hp _ hp']
  · intro x hx
    obtain ⟨hxF,he⟩ := hFl x hx
    have ex := (hLo x hx).resolve_right (not_lt_of_ge hr)
    have E := hLower ⟨f x,hxF⟩
    rw [masterIndependent_rawBit]
    cases ex
    exact E.trans he
  · intro x hx
    obtain ⟨hxF,he⟩ := hFu x hx
    have ex := (hHi x hx).resolve_right (not_lt_of_ge hr)
    have E := hUpper ⟨g x,hxF⟩
    rw [masterIndependent_rawBit]
    cases ex
    exact E.trans he
  · intro h0 x hx
    let w : PrefixPayloadWord r := (⟨h0⟩,completePayloadWord payload)
    have hw : w∈B.toFinset := by simp [B,selectedPayloadWord,h0,w]
    have X := hPayload ⟨w,hw⟩
    obtain ⟨j,hJ,hReading⟩ := completePayloadWord_reads payload x hx hP
    rw [masterIndependent_rawPayload,←hJ]
    exact (X j).trans hReading
  · intro hlim n hn
    let w : OrdinaryPathWord r := (⟨hlim⟩,pref)
    have hw : w∈F.path.toFinset := by simp [F,selectedPathWord,hlim,w]
    rw [masterIndependent_rawPath]
    exact hPath ⟨w,hw⟩ ⟨n,hn⟩

end IndependentMatching
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.IndependentMatching.physicalOrdinaryTrialsAt_to_actualIndependent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace IndependentMatching
open CommonMiddleWindow
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem rawIndependentVertex_key_of_owner (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (b c : Bool) (i j : ℕ)
    (e : Quot.mk (U.vertexSiteStep S k r) (b,b,i)=Quot.mk (U.vertexSiteStep S k r) (c,c,j)) :
    slotFor k b (r,i)=slotFor k c (r,j) := by
  rcases lt_trichotomy r.1 k.1 with h|h|h
  · have e' (b c : Bool) (h' : Quot.mk (U.vertexSiteStep S k r) (b,b,i)=
        Quot.mk (U.vertexSiteStep S k r) (c,c,j)) : i=j := by
      cases b <;> cases c
      · exact (U.endpointPair false).vertexOwner_injectiveOnSide S k r false
          (U.vertexQuotient_reflectsLocalOwners S k r false false false i j h')
      · exact (U.vertexQuotient_independent_endpoints_below S k r h i j).mp h'
      · exact ((U.vertexQuotient_independent_endpoints_below S k r h j i).mp h'.symm).symm
      · exact (U.endpointPair true).vertexOwner_injectiveOnSide S k r true
          (U.vertexQuotient_reflectsLocalOwners S k r true true true i j h')
    simp [slotFor,h,e' b c e]
  · have e' : r=k := Subtype.ext h
    subst r
    cases b <;> cases c
    · rw [(U.endpointPair false).vertexOwner_injectiveOnSide S k k false
        (U.vertexQuotient_reflectsLocalOwners S k k false false false i j e)]
    · exact (U.vertexQuotient_independent_endpoints_at S gap k i j e).elim
    · exact (U.vertexQuotient_independent_endpoints_at S gap k j i e.symm).elim
    · rw [(U.endpointPair true).vertexOwner_injectiveOnSide S k k true
        (U.vertexQuotient_reflectsLocalOwners S k k true true true i j e)]
  · cases b <;> cases c
    · rw [(U.endpointPair false).vertexOwner_injectiveOnSide S k r false
        (U.vertexQuotient_reflectsLocalOwners S k r false false false i j e)]
    · exact (U.vertexQuotient_independent_endpoints_gt S k r h i j e).elim
    · exact (U.vertexQuotient_independent_endpoints_gt S k r h j i e.symm).elim
    · rw [(U.endpointPair true).vertexOwner_injectiveOnSide S k r true
        (U.vertexQuotient_reflectsLocalOwners S k r true true true i j e)]

theorem independent_both_endpoints_row_below (A : ActualMasterBank U S k)
    (r : Rank a) (hr : r.1<k.1) (b c : Bool) (i : ℕ) :
    allRead S k (actualIndependent A) b r i=allRead S k (actualIndependent A) c r i := by
  have H := endpoints_agree_raw_below A.readFields.actualAmalgam r hr
  have E := independentEndpointView_reads A.readFields.actualAmalgam
  cases b <;> cases c
  · rfl
  · change (actualIndependent A).left r i=(actualIndependent A).right r i
    exact congrFun ((congrArg (fun z : Diagram (printedDiagramSpec S)=>z r) E.1).trans
      (H.trans (congrArg (fun z : Diagram (printedDiagramSpec S)=>z r) E.2).symm)) i
  · change (actualIndependent A).right r i=(actualIndependent A).left r i
    exact (congrFun ((congrArg (fun z : Diagram (printedDiagramSpec S)=>z r) E.1).trans
      (H.trans (congrArg (fun z : Diagram (printedDiagramSpec S)=>z r) E.2).symm)) i).symm
  · rfl

theorem independent_rawBit_below_side (A : ActualMasterBank U S k)
    (q r : Rank a) (h : q.1+1=r.1) (hr : r.1<k.1) (b c : Bool) (i j : ℕ) :
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k (actualIndependent A)) (.bit b q r h i j)=
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k (actualIndependent A)) (.bit c q r h i j) := by
  obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
  rw [occurrenceReadRaw_bit _ _ _ _ _ _ ⟨q,hq⟩ _ _ _ p e,
    occurrenceReadRaw_bit _ _ _ _ _ _ ⟨q,hq⟩ _ _ _ p e]
  exact congrArg (fun w => (Eq.mp (congrArg Shape.Entry e) w : ℕ→Bool) j)
    (independent_both_endpoints_row_below A r hr b c i)

theorem prefixActualTrialsAt_to_actualIndependent (A : ActualMasterBank U S k) (r : Rank a)
    (b : Bool) (hr : r.1<k.1) (gap : PrintedWidthTwo (L:=L) a)
    (H : ∀ (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r) (N : ℕ),
      ∃ n≥N, U.PrefixVertexRealizes S k hr A b b F (U.prefixPhysicalVertexTrial S k hr b b p n)) :
    OrdinaryTrialsAt (actualIndependent A) r b := by
  intro p avoid lo hi payload pref _ _ hC1 hC2 hP
  let f (x : LowerPort r) : OrdinaryIncoming r×ℕ := (x.1,x.2.2.1)
  let g (x : UpperPort r) : U.PrefixOutgoingPort S k r :=
    ⟨x.1,Quot.mk _ (x.2.1,x.2.1,x.2.2.1)⟩
  have ef (x y : LowerPort r) (e : f x=f y) : x.key k=y.key k := by
    have hx : x.1.1.1<k.1 := lt_of_lt_of_le (lt_add_one _) (x.1.2.trans_le hr.le)
    have hy : y.1.1.1<k.1 := lt_of_lt_of_le (lt_add_one _) (y.1.2.trans_le hr.le)
    have E : (x.1.1,x.2.2.1)=(y.1.1,y.2.2.1) := by
      exact congrArg (fun u : OrdinaryIncoming r×ℕ => (u.1.1,u.2)) e
    change (if x.1.1.1<k.1 then false else x.2.1,(x.1.1,x.2.2.1))=
      (if y.1.1.1<k.1 then false else y.2.1,(y.1.1,y.2.2.1))
    rw [ite_eq_left hx,ite_eq_left hy,E]
  have eg (x y : UpperPort r) (e : g x=g y) : x.key k=y.key k := by
    have E : x.1=y.1 := congrArg Sigma.fst e
    rcases x with ⟨qx,u⟩
    rcases y with ⟨qy,v⟩
    change qx=qy at E
    cases E
    have e' : Quot.mk (U.vertexSiteStep S k qx.1) (u.1,u.1,u.2.1)=
      Quot.mk (U.vertexSiteStep S k qx.1) (v.1,v.1,v.2.1) := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    exact rawIndependentVertex_key_of_owner (U:=U) (S:=S) gap qx.1 u.1 v.1 u.2.1 v.2.1 e'
  obtain ⟨Fl,vl,hFl⟩ := descendFiniteProbes lo f (fun x=>x.2.2.2)
    (fun x hx y hy e=>hC1 x hx y hy (ef x y e))
  obtain ⟨Fu,vu,hFu⟩ := descendFiniteProbes hi g (fun x=>x.2.2.2)
    (fun x hx y hy e=>hC2 x hx y hy (eg x y e))
  let F : U.PrefixVertexPattern S k r := ⟨Fl,vl,Fu,vu,selectedPathWord r pref,selectedPayloadWord r payload⟩
  obtain ⟨p',hp⟩ := find_the_physical_parent (S:=S) r p
  let f' := U.prefixPhysicalVertexTrial S k hr b b p'
  have hF' := U.prefixPhysicalVertexTrial_injective S k hr b b p'
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (avoid.preimage f' hF'.injOn)
  obtain ⟨n,hn,hLow,hHigh,hPath,hB⟩ := H p' F N
  refine ⟨f' n,?_,?_,?_,?_,?_,?_⟩
  · exact fun h=> (not_lt_of_ge hn) (Finset.mem_range.mp (hN (Finset.mem_preimage.mpr h)))
  · intro par hp'
    rw [←NodeChart.parentSlot_isParent _ hp',U.prefixPhysicalVertexTrial_parentSlot S k hr b b p',hp _ hp']
  · intro x hx
    obtain ⟨hX,e⟩ := hFl x hx
    exact (independent_rawBit_below_side A _ _ _ hr x.2.1 b _ _).trans
      ((masterIndependent_rawBit A b _ _ _ _ _).trans ((hLow ⟨f x,hX⟩).trans e))
  · intro x hx
    obtain ⟨hX,e⟩ := hFu x hx
    rw [masterIndependent_rawBit]
    have HH := hHigh ⟨g x,hX⟩
    have E := U.prefixOutgoingSite_raw S k r x.1.1 x.1.2 hr (x.1.2 ▸ add_one_le_iff.2 hr)
      (f' n) x.2.1 x.2.1 x.2.2.1
    exact (congrArg (A.readFields.bits r x.1.1 x.1.2) E.symm).trans (HH.trans e)
  · intro h0 x hx
    let w : PrefixPayloadWord r := (⟨h0⟩,completePayloadWord payload)
    have hw : w∈F.payload.toFinset := by simp [F,selectedPayloadWord,h0,w]
    have X := hB ⟨w,hw⟩
    obtain ⟨j,hJ,hReading⟩ := completePayloadWord_reads payload x hx hP
    rw [masterIndependent_rawPayload,←hJ]
    exact (X j).trans hReading
  · intro hlim n hn
    let w : OrdinaryPathWord r := (⟨hlim⟩,pref)
    have hw : w∈F.path.toFinset := by simp [F,selectedPathWord,hlim,w]
    rw [masterIndependent_rawPath]
    exact hPath ⟨w,hw⟩ ⟨n,hn⟩

end IndependentMatching
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.IndependentMatching.prefixActualTrialsAt_to_actualIndependent

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace IndependentMatching
open CommonMiddleWindow
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem trialBeyondFinite {f : ℕ→ℕ} (hf : Injective f) (D : Finset ℕ)
    (F : ℕ→Prop) (H : ∀ N,∃ n≥N,F n) : ∃ n, f n∉D ∧ F n := by
  obtain ⟨N,hN⟩ := Finset.exists_nat_subset_range (D.preimage f hf.injOn)
  obtain ⟨n,hn,h⟩ := H N
  exact ⟨n,fun h=>(not_lt_of_ge hn) (Finset.mem_range.mp (hN (Finset.mem_preimage.mpr h))),h⟩

theorem printedRank_at_or_two {a : Ordinal.{u}} (k r : Rank a) (hr : k.1≤r.1) :
    r=k ∨ r.1=k.1+1 ∨ r.1=k.1+2 ∨ k.1+2<r.1 := by
  rcases eq_or_lt_of_le hr with h|h
  · exact Or.inl (Subtype.ext h.symm)
  · have h₁ := add_one_le_iff.2 h
    rcases eq_or_lt_of_le h₁ with h|h
    · exact Or.inr (Or.inl h.symm)
    · have h₂ : k.1+2≤r.1 := by rw [←one_add_one_eq_two,←add_assoc]; exact add_one_le_iff.2 h
      exact Or.inr (Or.inr ((eq_or_lt_of_le h₂).imp Eq.symm id))

theorem noPayloadPastZero {r : Rank a} {b : Bool} (A : ActualMasterBank U S k)
    (hr : 0<r.1) (i : ℕ) (B : Option (PrefixPayloadWord r)) :
    ∀ w : B.toFinset,A.readFields.payload r w.1.1.down (Quot.mk _ (b,b,i))∈prefixPayloadCylinder w.1.2 :=
  fun w => False.elim (ne_of_gt hr w.1.1.down)

/-- On the actual master product, a single residual requirement supplies
every legal ordinary finite trial in the actual independent view. This
does not presume that its projection from a paired chart is open. -/
theorem actualIndependent_ordinaryTrials_residual [Countable (Rank a)]
    (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | OrdinaryTrials S k (actualIndependent A)}∈residual _ := by
  filter_upwards [all_prefix_actual_vertex_trials_residual (U:=U) (S:=S) (k:=k) gap,
    all_actualMaster_split_requests (U:=U) (S:=S) (k:=k) gap,
    all_endpoint_newClass_actual_patterns (U:=U) (S:=S) (k:=k) gap,
    all_extra_member_and_joint_class_patterns (U:=U) (S:=S) (k:=k) gap,
    all_nextOrdinary_actual_vertex_trials_residual (U:=U) (S:=S) (k:=k) gap,
    all_ordinary_actual_vertex_trials_residual (U:=U) (S:=S) (k:=k)] with A hPrefix hSplit hFirst hExtra hNext hRest
  intro r b _
  by_cases hr : r.1<k.1
  · exact prefixActualTrialsAt_to_actualIndependent A r b hr gap (hPrefix r hr b b)
  apply physicalOrdinaryTrialsAt_to_actualIndependent A r b (le_of_not_gt hr)
  intro p F B D
  rcases printedRank_at_or_two k r (le_of_not_gt hr) with h|h|h|h
  · subst r
    let f := (U.endpointOrdinarySplitReservoir b).raw U S k p
    obtain ⟨n,hD,hB,hP⟩ := trialBeyondFinite (U.endpointOrdinarySplitReservoir_raw_inj S k b p) D
      (fun n => U.OrdinaryVertexRealizes S k A b b F (f n) ∧
        ∀ w : B.toFinset,A.readFields.payload k w.1.1.down (Quot.mk _ (b,b,f n))∈printedFiniteWordCylinder w.1.2)
      (fun N=>U.endpointSplitRealizes_of_all_requests S k A b p F B N hSplit)
    exact ⟨f n,hD,U.endpointOrdinarySplitReservoir_parent S k b p n,hB,hP⟩
  · let κ := U.endpointIndependentTrialKind b
    let f := U.endpointNewClassRaw S k r h b p κ
    obtain ⟨n,hD,hF⟩ := trialBeyondFinite (endpointNewClassRaw_injective r h p κ) D
      (fun n=>U.OrdinaryVertexRealizes S k A b b F (f n))
      (fun N=>endpointFirstRealizes_of_all_requests A b r h p F N hFirst)
    have hpos : 0<r.1 := (zero_le : (0 : Ordinal)≤_).trans_lt ((lt_add_one k.1).trans_le h.symm.le)
    exact ⟨f n,hD,endpointNewClassRaw_parent r h p κ n,hF,noPayloadPastZero A hpos (f n) B⟩
  · have hpos : 0<r.1 := (zero_le : (0 : Ordinal)≤_).trans_lt (by
      rw [h,←one_add_one_eq_two,←add_assoc]
      exact (lt_add_one k.1).trans (lt_add_one _))
    by_cases he : (U.endpointPair b).extra b=true
    · let q : Rank a := ⟨k.1+1,(show k.1+1<r.1 by rw [h,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _).trans r.2⟩
      let f (n : ℕ) := U.endpointNewExtraRaw S k r h b he p n 0
      obtain ⟨n,hD,hF⟩ := trialBeyondFinite (endpointNewExtraRaw_joint_injective h he p) D
        (fun n=>U.OrdinaryVertexRealizes S k A b b F (f n))
        (fun N=>endpointExtraRealizes_of_all_requests A b q r rfl h he p F N
          (fun q' r' hq' hr' l hel p' FF bits=>(hExtra q' r' hq' hr' l hel p' FF bits).2))
      exact ⟨f n,hD,endpointNewExtraRaw_parent h he p n 0,hF,noPayloadPastZero A hpos (f n) B⟩
    · let Hleg : U.IsOrdinaryNextLeg b b := Or.inr (Bool.eq_false_iff.mpr he)
      let f := U.nextOrdinaryVertexTrial S k h b b Hleg p
      obtain ⟨n,hD,hF⟩ := trialBeyondFinite (U.nextOrdinaryVertexTrial_injective S k h b b Hleg p) D
        (fun n=>U.OrdinaryVertexRealizes S k A b b F (f n)) (hNext r h b b Hleg p F)
      exact ⟨f n,hD,U.nextOrdinaryVertexTrial_parentSlot S k h b b Hleg p n,hF,noPayloadPastZero A hpos (f n) B⟩
  · let f := U.ordinaryPhysicalVertexTrial S k h b b p
    obtain ⟨n,hD,hF⟩ := trialBeyondFinite (U.ordinaryPhysicalVertexTrial_injective S k h b b p) D
      (fun n=>U.OrdinaryVertexRealizes S k A b b F (f n)) (hRest r h b b p F)
    exact ⟨f n,hD,U.ordinaryPhysicalVertexTrial_parentSlot S k h b b p n,hF,
        noPayloadPastZero A ((zero_le : (0 : Ordinal)≤_).trans_lt h) (f n) B⟩

end IndependentMatching
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.IndependentMatching.actualIndependent_ordinaryTrials_residual
