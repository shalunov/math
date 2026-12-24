import IUPrintedJointParameterizedPrefixCopyDedupStock
import IUPrintedIndependentEndpointDispatch
import IUPrintedJointBottomPreparationsStock
import IUPrintedActualIndependentNonbitBridgeStock
import Mathlib.Topology.Baire.Lemmas
import IUInstantiatedPrintedIntervalTheorem
import IUOrdinalConditionalSpine
import Mathlib.Topology.Baire.BaireMeasurable
import IUIndependentPairTests
import IUAnalyticBairePullback
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.SetTheory.Cardinal.Arithmetic
import IUChapter4HeadlineFiberTests
import IUFSStrictnessVirtualBaire
import PrintedSimultaneousImprovement
import IUHeadlineFiberCanonizationClosedStock
import PrintedJointOptimalLaws

universe u v w z s f m t

open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Direct one-side specialization of the checked actual donors.
At split zero there are no identified ports from another side;
all six real/bit/path and terminal variants stay literal. -/
theorem endMenuActualCorpus_ordinary_ports {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i,k≤n ∧ ∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (parent part : ℕ)
    (O : Set PrintedCantor) (old : List ℕ) (F : Finset ℕ) (lower upper : List (ℕ×Bool))
    (hLo : (lower.map Prod.fst).Nodup) (hHi : (upper.map Prod.fst).Nodup)
    (hO : ∀ m∈parts part,∀ n z,Q.encode m n z∈O) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, printedHasParent (D:=D) (scheduleNode S r).parent parent i ∧
      (∀ (hr : r.1=0),printedRawBase S C r hr i∈O) ∧
      (∀ (hr : IsSuccLimit r.1) (n : ℕ) (hn : n<old.length),printedRawPath S C r hr i n=old[n]'hn) ∧
      (∀ (q : Rank a) (h : q.1+1=r.1) l,l∈lower → printedRawBit S C q r h i l.1=l.2) ∧
      (∀ (t : Rank a) (h : r.1+1=t.1) l,l∈upper → printedRawBit S C r t h l.1 i=l.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  have upperRead (t : Rank a) (h : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
      (ht : D.shape t=.successor ⟨r,htl⟩ h p') (i : ℕ)
      (hP : ∀ q∈upper,(Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) :
      ∀ (s : Rank a) (hs : r.1+1=s.1) l,l∈upper→printedRawBit S C r s hs l.1 i=l.2 := by
    intro s hs l hl
    have eq : t=s := Subtype.ext (h.symm.trans hs)
    subst s
    exact (occurrenceReadRaw_bit printedRawReaderSpec S t (fun _=>C) false t ⟨r,htl⟩ h l.1 i p' ht).trans (hP l hl)
  have parent_eq : ∀ p : Option (ParentSpec r),parentSpec (D.shape r)=p →
      (scheduleNode S r).parent=p :=
    fun p h=>(printedDiagramAddressData S).nodeParent r ▸ h
  have lowVoid : ∀ i, (∀ q : Rank a,q.1+1≠r.1) →
      ∀ (q : Rank a) (h : q.1+1=r.1) l,l∈lower→printedRawBit S C q r h i l.1=l.2 :=
    fun _ hn q h _ _ => (hn q h).elim
  have highVoid : ∀ i,(¬∃ t : Rank a,r.1+1=t.1) →
      ∀ (t : Rank a) (h : r.1+1=t.1) l,l∈upper→printedRawBit S C r t h l.1 i=l.2 :=
    fun _ hn t h _ _ => (hn ⟨t,h⟩).elim
  cases hSh : D.shape r with
  | base hr =>
    have hp : (scheduleNode S r).parent=none := parent_eq _ (by rw [hSh];rfl)
    have noLow : ∀ q : Rank a,q.1+1≠r.1 :=
      fun q h ↦ not_lt_zero ((lt_add_one q.1).trans_eq (h.trans hr))
    have noLim : ¬IsSuccLimit r.1 := fun h ↦ h.ne_zero hr
    by_cases ht : ∃ t : Rank a,r.1+1=t.1
    · obtain ⟨t,ht⟩ := ht
      obtain ⟨p',htl,hShT⟩ := shape_at_successor ht (D.shape t)
      obtain ⟨i,hi,_,hB,_,hU⟩ := printedActualCorpus_ordinary_bottom_donor
        S hc tag E Q parts A hA r hr hSh t ht htl p' hShT x part O hO upper F hHi
      exact ⟨i,hi,by rw [hp];trivial,fun _ ↦ hB,fun hl ↦ (noLim hl).elim,
        lowVoid i noLow,upperRead t ht htl p' hShT i hU⟩
    · obtain ⟨i,hi,_,hB,_⟩ := printedActualCorpus_terminal_bottom_donor
        S hc tag E Q parts A hA r hr hSh x part O hO F
      exact ⟨i,hi,by rw [hp];trivial,fun _ ↦ hB,fun hl ↦ (noLim hl).elim,
        lowVoid i noLow,highVoid i ht⟩
  | successor s hs p =>
    have hp : (scheduleNode S r).parent=p := parent_eq _ (by rw [hSh];rfl)
    have noBase : r.1≠0 := fun h ↦ not_lt_zero (s.2.trans_eq h)
    have noLim : ¬IsSuccLimit r.1 := fun h ↦ h.succ_ne s.1.1 (by simpa only [Order.succ_eq_add_one] using hs)
    have lowerRead (i : ℕ)
        (hP : ∀ q∈lower,(Eq.mp (congrArg Shape.Entry hSh) (C r i) : ℕ→Bool) q.1=q.2) :
        ∀ (q : Rank a) (h : q.1+1=r.1) l,l∈lower→printedRawBit S C q r h i l.1=l.2 := by
      intro q h l hl
      have eq : q=s.1 := occurrencePredUnique h hs
      subst q
      exact (occurrenceReadRaw_bit printedRawReaderSpec S r (fun _=>C) false r s hs i l.1 p hSh).trans (hP l hl)
    by_cases ht : ∃ t : Rank a,r.1+1=t.1
    · obtain ⟨t,ht⟩ := ht
      obtain ⟨p',htl,hShT⟩ := shape_at_successor ht (D.shape t)
      obtain ⟨i,hi,hP,_,hL,hU⟩ := printedActualCorpus_ordinary_successor_donor
        S hc tag E Q parts A hA r s.1 t hs s.2 p hSh ht htl p' hShT x parent part lower upper F hLo hHi
      exact ⟨i,hi,hp.symm ▸ hP,fun h ↦ (noBase h).elim,fun hl ↦ (noLim hl).elim,
        lowerRead i hL,upperRead t ht htl p' hShT i hU⟩
    · obtain ⟨i,hi,hP,_,hL⟩ := printedActualCorpus_terminal_successor_donor
        S hc tag E Q parts A hA r s.1 hs s.2 p hSh x parent part lower F hLo
      exact ⟨i,hi,hp.symm ▸ hP,fun h ↦ (noBase h).elim,fun hl ↦ (noLim hl).elim,
        lowerRead i hL,highVoid i ht⟩
  | limit hr ladder code =>
    have hp : (scheduleNode S r).parent=none := parent_eq _ (by rw [hSh];rfl)
    have noLow : ∀ q : Rank a,q.1+1≠r.1 :=
      fun q h ↦ hr.succ_ne q.1 (by simpa only [Order.succ_eq_add_one] using h)
    by_cases ht : ∃ t : Rank a,r.1+1=t.1
    · obtain ⟨t,ht⟩ := ht
      obtain ⟨p',htl,hShT⟩ := shape_at_successor ht (D.shape t)
      obtain ⟨i,hi,_,hL,hU⟩ := printedActualCorpus_ordinary_limit_donor
        S hc tag E Q parts A hA r hr t ht htl p' hShT x part old upper F hHi
      exact ⟨i,hi,by rw [hp];trivial,fun e ↦ (hr.ne_zero e).elim,fun _ ↦ hL,
        lowVoid i noLow,upperRead t ht htl p' hShT i hU⟩
    · obtain ⟨i,hi,_,hL⟩ := printedActualCorpus_terminal_limit_donor
        S hc tag E Q parts A hA r hr x part old F
      exact ⟨i,hi,by rw [hp];trivial,fun e ↦ (hr.ne_zero e).elim,fun _ ↦ hL,
        lowVoid i noLow,highVoid i ht⟩

#print axioms endMenuActualCorpus_ordinary_ports

end
end InvariantsUniversality.Chapter4.Interval


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
noncomputable section

theorem endMenu_normalize_port_list {T : Type*} (P : List T) (f : T→ℕ) (g : T→Bool)
    (h : ∀ x∈P,∀ y∈P,f x=f y→g x=g y) :
    ∃ Q : List (ℕ×Bool),(Q.map Prod.fst).Nodup ∧
      ∀ x∈P,(f x,g x)∈Q := by
  let D := (P.map f).toFinset
  let b (j : ℕ) := decide (∃ x∈P,f x=j ∧ g x=true)
  let Q := D.toList.map (fun i => (i,b i))
  have e : Q.map Prod.fst=D.toList := by simp [Q,List.map_map,Function.comp_def]
  refine ⟨Q,e.symm ▸ D.nodup_toList,?_⟩
  intro x hx
  have hb : b (f x)=g x := by
    cases hg : g x with
    | true => exact decide_eq_true ⟨x,hx,rfl,hg⟩
    | false =>
      apply decide_eq_false
      rintro ⟨y,hy,he,ht⟩
      exact Bool.noConfusion (ht.symm.trans ((h y hy x hx he).trans hg))
  rw [←hb]
  exact List.mem_map.mpr ⟨f x,Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hx)),rfl⟩

theorem endMenu_payload_open_nonempty (p : List (ℕ×Bool))
    (h : ∀ x∈p,∀ y∈p,x.1=y.1→x.2=y.2) :
    let O := {x : PrintedCantor | ∀ v∈p,x v.1=v.2}
    IsOpen O ∧ O.Nonempty := by
  let O := {x : PrintedCantor | ∀ v∈p,x v.1=v.2}
  constructor
  · have e : O=⋂ v∈p.toFinset,(fun x : PrintedCantor ↦ x v.1) ⁻¹' {v.2} := by
      ext x
      simp [O]
    change IsOpen O
    rw [e]
    exact isOpen_biInter_finset fun _ _ ↦ (isOpen_discrete _).preimage (continuous_apply _)
  · let x (j : ℕ) := decide (∃ v∈p,v.1=j ∧ v.2=true)
    refine ⟨x,?_⟩
    intro v hv
    cases hv' : v.2 with
    | true => exact decide_eq_true ⟨v,hv,rfl,hv'⟩
    | false =>
      apply decide_eq_false
      rintro ⟨w,hw,he,ht⟩
      exact Bool.noConfusion (ht.symm.trans ((h w hw v hv he).trans hv'))

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem endMenu_pair_rawBase (p : IndependentPairData (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (hr : r.1=0) (i : ℕ) :
    readPayload p s r hr i=printedRawBase S (readSide p s) r hr i := by
  unfold readPayload printedRawBase
  rw [occurrenceReadRaw_base _ _ _ _ _ _ _ _ (shape_at_base ((printedDiagramSpec S).shape r) hr),
    occurrenceReadRaw_base _ _ _ _ _ _ _ _ (shape_at_base ((printedDiagramSpec S).shape r) hr)]
  rfl

theorem endMenu_pair_rawPath (p : IndependentPairData (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i : ℕ) :
    readPath p s r hr i=printedRawPath S (readSide p s) r hr i := by
  unfold readPath printedRawPath
  rw [occurrenceReadRaw_path _ _ _ _ _ _ _ _ _ _ (scheduleShape_limit S r hr),
    occurrenceReadRaw_path _ _ _ _ _ _ _ _ _ _ (scheduleShape_limit S r hr)]
  rfl

theorem endMenu_pair_rawBit (p : IndependentPairData (printedDiagramSpec S) k.1) (s : Bool)
    (q r : Rank a) (hr : q.1+1=r.1) (i j : ℕ) :
    rawBit p s q r hr i j=printedRawBit S (readSide p s) q r hr i j := by
  obtain ⟨par,hlt,hE⟩ := shape_at_successor hr ((printedDiagramSpec S).shape r)
  unfold rawBit printedRawBit
  rw [occurrenceReadRaw_bit _ _ _ _ _ _ ⟨q,hlt⟩ _ _ _ par hE,
    occurrenceReadRaw_bit _ _ _ _ _ _ ⟨q,hlt⟩ _ _ _ par hE]
  rfl

set_option maxHeartbeats 2400000 in
/-- Only same-side actual donors are used in the rank-zero independent
pair, as all tested ranks and ports are private. -/
theorem endMenu_ordinary_trials_at_zero
    (hk : k.1=0) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : Bool→PrintedBottomWordCode) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i,k≤n ∧ ∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ s part m n z,m∈printedLookupCylinderPartition part →
      (Q s).encode m n z∈printedLookupPool part)
    (x : Bool→Diagram (printedDiagramSpec S))
    (hSide : ∀ s,readSide p s=printedConcreteMasterCorpus S hc tag E (Q s)
      (fun r ℓ B => A (printedLookupKey tag r ℓ B)) (x s)) :
    OrdinaryTrials S k p := by
  intro r b _ parent avoid lo hi payload pref hActLo hActHi hLo hHi hp
  have hloSide (q : LowerPort r) (hq : q∈lo) : q.2.1=b := by
    have h := hActLo q hq
    simpa only [activeAt,hk,not_lt_zero,or_false] using h
  have hhiSide (q : UpperPort r) (hq : q∈hi) : q.2.1=b := by
    have h := hActHi q hq
    simpa only [activeAt,hk,not_lt_zero,or_false] using h
  have hL (q : LowerPort r) (hq : q∈lo) (v : LowerPort r) (hv : v∈lo)
      (hi : q.2.2.1=v.2.2.1) : q.2.2.2=v.2.2.2 := by
    apply hLo q hq v hv
    have eR : q.1.1=v.1.1 := occurrencePredUnique q.1.2 v.1.2
    simp only [LowerPort.key,slotFor,hk,not_lt_zero,ite_false,hloSide q hq,hloSide v hv,eR,hi]
  have hT (q : UpperPort r) (hq : q∈hi) (v : UpperPort r) (hv : v∈hi)
      (h : q.2.2.1=v.2.2.1) : q.2.2.2=v.2.2.2 := by
    apply hHi q hq v hv
    have eR : q.1.1=v.1.1 := Subtype.ext (q.1.2.symm.trans v.1.2)
    simp only [UpperPort.key,slotFor,hk,not_lt_zero,ite_false,hhiSide q hq,hhiSide v hv,eR,h]
  obtain ⟨Lo,hLoN,hLoRead⟩ := endMenu_normalize_port_list lo (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2) hL
  obtain ⟨Hi,hHiN,hHiRead⟩ := endMenu_normalize_port_list hi (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2) hT
  let O := {z : PrintedCantor | ∀ q∈payload,z q.1=q.2}
  obtain ⟨oO,nO⟩ := endMenu_payload_open_nonempty payload hp
  obtain ⟨part,hPart⟩ := printedLookupPool_refines_every_open O oO nO
  obtain ⟨i,hiA,hPar,hB,hP,hBLo,hBHi⟩ := endMenuActualCorpus_ordinary_ports S hc tag E (Q b)
    printedLookupCylinderPartition A hA (x b) r parent part O pref avoid Lo Hi hLoN hHiN
    (fun m hm n z ↦ hPart (hPool b part m n z hm))
  refine ⟨i,hiA,?_,?_,?_,?_,?_⟩
  · intro q hq
    rw [hq] at hPar
    exact hPar
  · intro q hq
    rw [show q.2.1=b from hloSide q hq]
    change rawBit p b q.1.1 r q.1.2 i q.2.2.1=q.2.2.2
    rw [endMenu_pair_rawBit,hSide b]
    exact hBLo q.1.1 q.1.2 _ (hLoRead q hq)
  · intro q hq
    rw [show q.2.1=b from hhiSide q hq]
    change rawBit p b r q.1.1 q.1.2 q.2.2.1 i=q.2.2.2
    rw [endMenu_pair_rawBit,hSide b]
    exact hBHi q.1.1 q.1.2 _ (hHiRead q hq)
  · intro hr q hq
    change readPayload p b r hr i q.1=q.2
    rw [endMenu_pair_rawBase,hSide b]
    exact hB hr q hq
  · intro hr n hn
    change readPath p b r hr i n=pref[n]'hn
    rw [endMenu_pair_rawPath,hSide b]
    exact hP hr n hn

#print axioms endMenu_ordinary_trials_at_zero

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval
noncomputable section

/-- A single supported bottom encoding yields continuum many disjoint
literal bottom alphabets. The terminal label is added even to words
consisting exclusively of common dummy markers. -/
def PrintedBottomWordCode.appendLabel (Q : PrintedBottomWordCode) (w : PrintedCantor) :
    PrintedBottomWordCode where
  encode m n f := Q.encode m (n+1) (Fin.snoc f w)
  continuous_slice m n := (Q.continuous_slice m (n+1)).comp <|
    continuous_pi fun k ↦ Fin.lastCases (by
      simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Fin n→PrintedCantor ↦ w)))
      (fun i ↦ by simpa only [Fin.snoc_castSucc] using
        (continuous_apply i : Continuous (fun x : Fin n→PrintedCantor ↦ x i))) k
  disjoint_slices m n p q h := Q.disjoint_slices m (n+1) p (q+1) (by
    intro eq
    have hm : m=p := congrArg (fun z : ℕ×ℕ ↦ z.1) eq
    have hn : n=q := Nat.succ.inj (congrArg (fun z : ℕ×ℕ ↦ z.2) eq)
    exact h (Prod.ext hm hn))
    |>.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  each_injective m n f g h := by
    have eq := Q.each_injective m (n+1) h
    funext i
    simpa only [Fin.snoc_castSucc] using congrFun eq i.castSucc

theorem PrintedBottomWordCode.appendLabel_cross
    (Q : PrintedBottomWordCode) {w w' : PrintedCantor}
    (m n p q : ℕ) (f : Fin n→PrintedCantor) (g : Fin q→PrintedCantor)
    (h : (Q.appendLabel w).encode m n f=(Q.appendLabel w').encode p q g) : w=w' := by
  have hI : (m,n+1)=(p,q+1) := by
    by_contra hN
    exact Set.disjoint_left.1 (Q.disjoint_slices m (n+1) p (q+1) hN)
      ⟨Fin.snoc f w,rfl⟩ ⟨Fin.snoc g w',h.symm⟩
  have hm : m=p := congrArg Prod.fst hI
  have hn : n=q := Nat.succ.inj (congrArg Prod.snd hI)
  subst p
  subst q
  have eq := Q.each_injective m (n+1) h
  simpa only [Fin.snoc_last] using congrFun eq (Fin.last n)

/-- The prescribed reservoir pools remain unchanged when adding the
label. Every output is still an output of the very same global Q. -/
theorem PrintedBottomWordCode.appendLabel_pool
    (Q : PrintedBottomWordCode) (w : PrintedCantor)
    (h : ∀ p m n z,m∈printedLookupCylinderPartition p → Q.encode m n z∈printedLookupPool p) :
    ∀ p m n z,m∈printedLookupCylinderPartition p → (Q.appendLabel w).encode m n z∈printedLookupPool p :=
  fun p m n z hm ↦ h p m (n+1) (Fin.snoc z w) hm

theorem printedCorpus_labeled_bottom_disjoint
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    {w w' : PrintedCantor} (hn : w≠w')
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ) :
    printedCorpusBottom S hc E (Q.appendLabel w) r hr h x i≠
      printedCorpusBottom S hc E (Q.appendLabel w') r hr h y j := by
  intro e
  unfold printedCorpusBottom printedBottomBodyReal at e
  exact hn (Q.appendLabel_cross _ _ _ _ _ _ e)

#print axioms PrintedBottomWordCode.appendLabel_cross
#print axioms printedCorpus_labeled_bottom_disjoint

end
end InvariantsUniversality.Chapter4.Interval


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval
noncomputable section

variable {I : Type u} [Countable I] {A : I→Type v}
    [∀ i,TopologicalSpace (A i)] [∀ i,SecondCountableTopology (A i)]

abbrev EndMenuBottomAssignments (B : Set I) :=
  ℕ × (Σ n : ℕ,Fin n↪B)

def endMenuBottomRequestSites {B : Set I} (j : EndMenuBottomAssignments B) :
    Fin j.2.1↪I := j.2.2.trans (Function.Embedding.subtype _)

def endMenuBottomRequestSplit {B : Set I} (C : ∀ i : B,A i.val≃ₜPrintedCantor)
    (j : EndMenuBottomAssignments B) :
    (∀ i,A i) ≃ₜ (Fin j.2.1→PrintedCantor) ×
      (∀ i : {i // i∉range (endMenuBottomRequestSites j)},A i.1) :=
  printedFinitePiPayloadSplit (endMenuBottomRequestSites j) (fun i ↦ C (j.2.2 i))

def endMenuBottomRequests (B : Set I) (C : ∀ i : B,A i.val≃ₜPrintedCantor)
    (U : ℕ→Set (∀ i,A i)) (oU : ∀ n,IsOpen (U n)) (dU : ∀ n,Dense (U n)) :
    PrintedGoodPayloadRequests.{u,max u v} where
  index := EndMenuBottomAssignments B
  countable := by
    let _ : Countable B := inferInstance
    let _ (n : ℕ) : Countable (Fin n↪B) :=
      Function.Injective.countable (f:=fun e : Fin n↪B ↦ (e : Fin n→B))
       (fun _ _ eq ↦ Function.Embedding.ext (congrFun eq))
    infer_instance
  arity j := j.2.1
  Tail j := ∀ i : {i // i∉range (endMenuBottomRequestSites j)},A i.1
  topologies := fun _ ↦ inferInstance
  second := fun _ ↦ inferInstance
  good j := (endMenuBottomRequestSplit C j).symm ⁻¹' U j.1
  hOpen j := (oU j.1).preimage (endMenuBottomRequestSplit C j).symm.continuous
  hDense j := (endMenuBottomRequestSplit C j).symm.isOpenQuotientMap.dense_preimage_iff.mpr (dU j.1)

/-- Actual arbitrary finite selection in the independent product. A
separate measurable selection of the matching realizer is unnecessary
in the downstream test, which needs only membership of an invariant
two-input relation for each pair. -/
theorem endMenuSupportedBottom_meets_open
    (B : Set I) (C : ∀ i : B,A i.val≃ₜPrintedCantor)
    (U : ℕ→Set (∀ i,A i)) (oU : ∀ n,IsOpen (U n)) (dU : ∀ n,Dense (U n))
    (Q : PrintedBottomWordCode) (hQ : (endMenuBottomRequests B C U oU dU).Supports Q)
    (j : EndMenuBottomAssignments B) (m n : Fin j.2.1→ℕ)
    (w : ∀ i,Fin (n i)→PrintedCantor) (hDistinct : Injective (fun i ↦ Q.encode (m i) (n i) (w i)))
    (O : Set (∀ i,A i)) (oO : IsOpen O)
    (hO : (O∩{x | ∀ i,C (j.2.2 i) (x (j.2.2 i).val)=Q.encode (m i) (n i) (w i)}).Nonempty) :
    ∃ x∈O,x∈U j.1 ∧ ∀ i,C (j.2.2 i) (x (j.2.2 i).val)=Q.encode (m i) (n i) (w i) := by
  let e := endMenuBottomRequestSplit C j
  let W (i : Fin j.2.1) := Q.encode (m i) (n i) (w i)
  let v (y : ∀ i : {i // i∉range (endMenuBottomRequestSites j)},A i.1) := e.symm (W,y)
  have vCont : Continuous v := e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hM (x : ∀ i,A i) : (e x).1=W ↔ ∀ i,C (j.2.2 i) (x (j.2.2 i).val)=W i := by
    rw [funext_iff]
    exact Iff.rfl
  have hNO : (v ⁻¹' O).Nonempty := by
    obtain ⟨x,hx,hv⟩ := hO
    refine ⟨(e x).2,?_⟩
    change e.symm (W,(e x).2)∈O
    rw [show (W,(e x).2)=e x from Prod.ext ((hM x).2 hv).symm rfl,
      Homeomorph.symm_apply_apply]
    exact hx
  have hd : Dense (v ⁻¹' U j.1) := (hQ j m n w hDistinct).2
  obtain ⟨y,hy,hy'⟩ := hd.exists_mem_open (oO.preimage vCont) hNO
  refine ⟨v y,hy',hy,(hM _).1 ?_⟩
  change (e (e.symm (W,y))).1=W
  rw [Homeomorph.apply_symm_apply]

#print axioms endMenuSupportedBottom_meets_open

end
end InvariantsUniversality.Chapter4.Interval


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open CommonMiddleWindow
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

def endMenuIndependentBottomValue (p : IndependentPairData (printedDiagramSpec S) k.1)
    (i : independentBottomOwners k) : PrintedCantor :=
  independentBottomFibre S k i (printedIndependentFields (printedDiagramSpec S) k.1 p i.val)

theorem endMenuIndependentBottomAt_injective_in_zero (hk : k.1=0)
    (C : ClosedSourceSupport S k) :
    Injective (fun x : {z : C.slots // z.val.rank.1=0} ↦
      independentBottomAt (k:=k) x.val.val.side x.val.val.rank x.property x.val.val.index) := by
  intro x y he
  have hSite := congrArg Subtype.val he
  have hs (v : Bool) (r : Rank a) (i : ℕ) : (independentSiteAt (k:=k) v r i).side k.1=v := by
    rw [independentSiteAt_side,hk]
    simp only [not_lt_zero,ite_false]
  have h : x.val.val=y.val.val := by
    change independentSiteAt (k:=k) x.val.val.side x.val.val.rank x.val.val.index =
      independentSiteAt (k:=k) y.val.val.side y.val.val.rank y.val.val.index at hSite
    have eS := congrArg (PrintedIndependentSite.side k.1) hSite
    rw [hs,hs] at eS
    have eR := congrArg (PrintedIndependentSite.rank k.1) hSite
    rw [independentSiteAt_rank,independentSiteAt_rank] at eR
    have eI := congrArg (PrintedIndependentSite.slot k.1) hSite
    rw [independentSiteAt_slot,independentSiteAt_slot] at eI
    have reconstruct (x y : RawSource a) (hS : x.side=y.side)
        (hR : x.rank=y.rank) (hI : x.index=y.index) : x=y := by
      cases x
      cases y
      simp_all only
    exact reconstruct _ _ eS eR eI
  exact Subtype.ext (Subtype.ext h)

theorem endMenuIndependentSecond (s : PrintedIndependentSite (a:=a) k.1) :
    SecondCountableTopology (s.Fibre (printedDiagramSpec S) k.1) := by
  let _ : PolishSpace (s.Fibre (printedDiagramSpec S) k.1) := shapeEntryPolish _
  infer_instance

set_option maxHeartbeats 1500000 in
/-- All old tested bottom tuples are truly realized in the same
globally supported word code. This supplies the exact independent
pair section hypothesis at split zero. -/
theorem endMenuIndependentBottomSections_zero
    [Countable (Rank a)] (hk : k.1=0)
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (Q : PrintedBottomWordCode)
    (hQp : ∀ i : independentBottomOwners k, ∃ (m n : ℕ) (w : Fin n→PrintedCantor),
      endMenuIndependentBottomValue p i=Q.encode m n w)
    (hInj : Injective (endMenuIndependentBottomValue p))
    (U : ℕ→Set (IndependentPairData (printedDiagramSpec S) k.1))
    (oU : ∀ n,IsOpen (U n)) (dU : ∀ n,Dense (U n))
    (hQ : let _ : ∀ i : PrintedIndependentSite (a:=a) k.1,
        SecondCountableTopology (i.Fibre (printedDiagramSpec S) k.1) :=
        endMenuIndependentSecond (S:=S) (k:=k)
      let H := printedIndependentFields (printedDiagramSpec S) k.1
      let V := fun n ↦ H.symm ⁻¹' U n
      (endMenuBottomRequests (A:=fun s : PrintedIndependentSite (a:=a) k.1 ↦ s.Fibre (printedDiagramSpec S) k.1)
        (independentBottomOwners k) (independentBottomFibre S k) V
        (fun n ↦ (oU n).preimage H.symm.continuous)
        (fun n ↦ H.symm.isOpenQuotientMap.dense_preimage_iff.mpr (dU n))).Supports Q)
    (n : ℕ) : FiniteBottomSectionsFor p (U n) := by
  let _ : ∀ i : PrintedIndependentSite (a:=a) k.1,
      SecondCountableTopology (i.Fibre (printedDiagramSpec S) k.1) :=
      endMenuIndependentSecond (S:=S) (k:=k)
  let H := printedIndependentFields (printedDiagramSpec S) k.1
  let V := fun n ↦ H.symm ⁻¹' U n
  let B := independentBottomOwners k
  let C := independentBottomFibre S k
  intro F R O oO nO
  let J := {z : F.slots // z.val.rank.1=0}
  let _ : Fintype J := Fintype.ofFinite _
  let src (x : J) : B := independentBottomAt (k:=k) x.val.val.side x.val.val.rank x.2 x.val.val.index
  let tgt (x : J) : B := moveIndependentBottom R (src x)
  have hI : Injective tgt := (moveIndependentBottom R).injective.comp (endMenuIndependentBottomAt_injective_in_zero hk F)
  let e₀ := (Fintype.equivFin J).symm
  let e : Fin (Fintype.card J)↪B := e₀.toEmbedding.trans ⟨tgt,hI⟩
  let j : EndMenuBottomAssignments B := ⟨n, Fintype.card J,e⟩
  choose m l w read using fun z : Fin (Fintype.card J) ↦ hQp (src (e₀ z))
  have hDis : Injective (fun z ↦ Q.encode (m z) (l z) (w z)) := by
    intro i j h
    exact e₀.injective ((endMenuIndependentBottomAt_injective_in_zero hk F)
      (hInj ((read i).trans (h.trans (read j).symm))))
  have hEq (d : IndependentPairData (printedDiagramSpec S) k.1) (x : J) :
      endMenuIndependentBottomValue d (tgt x)=endMenuIndependentBottomValue p (src x) ↔
      readPayload d x.val.val.side x.val.val.rank x.2 ((IndependentMatching.read R x.val.val.side).perm x.val.val.rank x.val.val.index)=
        readPayload (act p R) x.val.val.side x.val.val.rank x.2 ((IndependentMatching.read R x.val.val.side).perm x.val.val.rank x.val.val.index) := by
    let s := x.val.val.side
    let r := x.val.val.rank
    let i := x.val.val.index
    have ht : tgt x=independentBottomAt (k:=k) s r x.2
        ((IndependentMatching.read R s).perm r i) := moveIndependentBottom_apply_at R s r x.2 i
    change endMenuIndependentBottomValue d (tgt x)=endMenuIndependentBottomValue p (src x) ↔ _
    rw [ht,show src x=independentBottomAt (k:=k) s r x.2 i from rfl]
    unfold endMenuIndependentBottomValue
    rw [independentBottomAt_reads,independentBottomAt_reads,readPayload_act_at_image]
  have hSection (d : IndependentPairData (printedDiagramSpec S) k.1) :
      d∈F.BottomSection p R ↔ ∀ z : Fin (Fintype.card J),
        C (e z) (H d (e z).val)=Q.encode (m z) (l z) (w z) := by
    constructor
    · intro h z
      let x := e₀ z
      have h' := (hEq d x).2 (h x.val.val x.val.property x.property)
      exact h'.trans (read z)
    · intro h slot hs hr
      let x : J := ⟨⟨slot,hs⟩,hr⟩
      let z := e₀.symm x
      have h₁ := h z
      change endMenuIndependentBottomValue d (tgt (e₀ z))=Q.encode (m z) (l z) (w z) at h₁
      have h₂ := h₁.trans (read z).symm
      rw [show e₀ z=x from e₀.apply_symm_apply x] at h₂
      exact (hEq d x).1 h₂
  have HNO : ((H.symm ⁻¹' O)∩{x | ∀ z,C (e z) (x (e z).val)=Q.encode (m z) (l z) (w z)}).Nonempty := by
    obtain ⟨d,hD,hB⟩ := nO
    refine ⟨H d,?_,(hSection d).1 hB⟩
    change H.symm (H d)∈O
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨y,hy,hU,hS⟩ := endMenuSupportedBottom_meets_open B C V
    (fun n ↦ (oU n).preimage H.symm.continuous)
    (fun n ↦ H.symm.isOpenQuotientMap.dense_preimage_iff.mpr (dU n))
    Q hQ j m l w hDis (H.symm ⁻¹' O) (oO.preimage H.symm.continuous) HNO
  refine ⟨H.symm y,hy,(hSection _).2 ?_,hU⟩
  rw [Homeomorph.apply_symm_apply]
  exact hS

#print axioms endMenuIndependentBottomSections_zero

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open CommonMiddleWindow
noncomputable section

def endMenuIndependentZeroHomeo {a : Ordinal.{u}} (D : DiagramSpec a) {k : Ordinal.{u}}
    (hk : k=0) : IndependentPairData D k ≃ₜ Diagram D × Diagram D := by
  let E := rawPrefixSuffix D k
  let F (p : Diagram D × Diagram D) : IndependentPairData D k :=
    ((E p.1).1,(E p.1).2,(E p.2).2)
  have pre (x y : Diagram D) : (E x).1=(E y).1 := by
    funext r
    exact (not_lt_zero (lt_of_lt_of_eq r.property hk)).elim
  refine {
    toFun := fun p ↦ (p.left,p.right)
    invFun := F
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (IndependentPairData.left_continuous D k).prodMk
      (IndependentPairData.right_continuous D k)
    continuous_invFun := ?_ }
  · intro p
    have hL : E p.left=(p.1,p.2.1) := E.apply_symm_apply _
    have hR : E p.right=(p.1,p.2.2) := E.apply_symm_apply _
    change ((E p.left).1,(E p.left).2,(E p.right).2)=p
    rw [hL,hR]
  · intro p
    change (E.symm ((E p.1).1,(E p.1).2),E.symm ((E p.1).1,(E p.2).2))=p
    apply Prod.ext
    · exact E.symm_apply_apply p.1
    · rw [pre p.1 p.2]
      exact E.symm_apply_apply p.2
  · exact (continuous_fst.comp (E.continuous.comp continuous_fst)).prodMk
      ((continuous_snd.comp (E.continuous.comp continuous_fst)).prodMk
        (continuous_snd.comp (E.continuous.comp continuous_snd)))

theorem endMenuIndependentZeroHomeo_symm_side {a : Ordinal.{u}}
    {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    (hk : k.1=0) (x : Bool→Diagram (printedDiagramSpec S)) (s : Bool) :
    readSide ((endMenuIndependentZeroHomeo (printedDiagramSpec S) hk).symm (x false,x true)) s=x s := by
  have h := (endMenuIndependentZeroHomeo (printedDiagramSpec S) hk).apply_symm_apply (x false,x true)
  change (((endMenuIndependentZeroHomeo (printedDiagramSpec S) hk).symm (x false,x true)).left,
      ((endMenuIndependentZeroHomeo (printedDiagramSpec S) hk).symm (x false,x true)).right)=(x false,x true) at h
  cases s
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem endMenuIndependentBottomAt_normalize (hk : k.1=0) (j : independentBottomOwners k) :
    ∃ (s : Bool) (i : ℕ),j=independentBottomAt (k:=k) s (actualBottomRank k) rfl i := by
  obtain ⟨j,hj⟩ := j
  cases j with
  | inl j =>
    exact (not_lt_zero (lt_of_lt_of_eq j.1.2 hk)).elim
  | inr j =>
    obtain ⟨s,r,i⟩ := j
    have e : r.val=actualBottomRank k := hj
    refine ⟨s,i,Subtype.ext ?_⟩
    unfold independentBottomAt independentSiteAt
    simp only
    rw [dite_eq_right (by rw [hk]; exact not_lt_zero)]
    have ha : r=(⟨actualBottomRank k,by rw [hk]; exact not_lt_zero⟩ : {r : Rank a // ¬r.1<k.1}) :=
      Subtype.ext e
    subst r
    rfl

theorem endMenu_bottom_read_actual
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : Bool→PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (x : Bool→Diagram (printedDiagramSpec S))
    (hSide : ∀ s,readSide p s=printedConcreteMasterCorpus S hc tag E (Q s) T (x s))
    (s : Bool) (r : Rank a) (hr : r.1=0) (i : ℕ) :
    endMenuIndependentBottomValue p (independentBottomAt (k:=k) s r hr i)=
      printedCorpusBottom S hc E (Q s) r hr (shape_at_base ((printedDiagramSpec S).shape r) hr) (x s) i := by
  rw [endMenuIndependentBottomValue,independentBottomAt_reads,endMenu_pair_rawBase,hSide]
  exact printedConcreteMasterCorpus_base_read S hc tag E (Q s) T r hr _ (x s) i

#print axioms endMenuIndependentZeroHomeo
#print axioms endMenuIndependentBottomAt_normalize
#print axioms endMenu_bottom_read_actual

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open CommonMiddleWindow
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem endMenu_labeled_pair_atoms (hk : k.1=0)
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hT : ∀ r ℓ (B C : PrintedRestrictionCode),B≠C →
      ∃ n,A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C))
    (w : Bool→PrintedCantor) (hw : Injective w)
    (x : Bool→Diagram (printedDiagramSpec S))
    (hSide : ∀ s,readSide p s=printedConcreteMasterCorpus S hc tag E (Q.appendLabel (w s))
      (fun r ℓ B => A (printedLookupKey tag r ℓ B)) (x s)) :
    WholeTreePathsDistinct p ∧
      (∀ j : independentBottomOwners k, ∃ (m n : ℕ) (v : Fin n→PrintedCantor),
        endMenuIndependentBottomValue p j=Q.encode m n v) ∧
      Injective (endMenuIndependentBottomValue p) := by
  let T := fun r ℓ B => A (printedLookupKey tag r ℓ B)
  let Q' := fun s ↦ Q.appendLabel (w s)
  let r₀ := actualBottomRank k
  let sh := shape_at_base ((printedDiagramSpec S).shape r₀) (show r₀.1=0 from rfl)
  have hRead (s : Bool) (i : ℕ) :
      endMenuIndependentBottomValue p (independentBottomAt (k:=k) s r₀ rfl i)=
        printedCorpusBottom S hc E (Q' s) r₀ rfl sh (x s) i :=
    endMenu_bottom_read_actual p hc tag E Q' T x hSide s r₀ rfl i
  refine ⟨?_,?_,?_⟩
  · intro s t r hr i j hSame hDiff hPath
    have e : s=t := by
      rcases hSame with eq|h
      · exact eq
      · rw [hk] at h
        exact (hr.ne_zero (le_antisymm h zero_le)).elim
    subst t
    rw [endMenu_pair_rawPath,endMenu_pair_rawPath,hSide] at hPath
    have eq := printedActualCorpus_raw_paths_injective hc tag E (Q' s) A hT (x s) r hr hPath
    exact hDiff (by rw [eq])
  · intro v
    obtain ⟨s,i,rfl⟩ := endMenuIndependentBottomAt_normalize hk v
    rw [hRead]
    unfold printedCorpusBottom printedBottomBodyReal Q' PrintedBottomWordCode.appendLabel
    exact ⟨_,_,_,rfl⟩
  · intro u v he
    obtain ⟨s,i,rfl⟩ := endMenuIndependentBottomAt_normalize hk u
    obtain ⟨t,j,rfl⟩ := endMenuIndependentBottomAt_normalize hk v
    have he' := he
    rw [hRead,hRead] at he'
    have e : s=t := by
      by_contra h
      exact (printedCorpus_labeled_bottom_disjoint S hc E Q r₀ rfl sh
        (fun e=>h (hw e)) (x s) (x t) i j) he'
    subst t
    have e₁ : printedRawBase S (readSide p s) r₀ rfl i=
        printedRawBase S (readSide p s) r₀ rfl j := by
      have ri := endMenu_pair_rawBase p s r₀ (show r₀.1=0 from rfl) i
      have rj := endMenu_pair_rawBase p s r₀ (show r₀.1=0 from rfl) j
      apply ri.symm.trans
      apply Eq.trans _ rj
      exact (independentBottomAt_reads p s r₀ rfl i).symm.trans
        (he.trans (independentBottomAt_reads p s r₀ rfl j))
    rw [hSide] at e₁
    have eq := printedActualCorpus_raw_base_injective hc tag E (Q' s) A hT (x s) r₀ rfl e₁
    rw [eq]

#print axioms endMenu_labeled_pair_atoms

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open CommonMiddleWindow
noncomputable section

set_option maxHeartbeats 2500000 in
/-- A fixed independent rank-zero bank has a continuum of simultaneous
full-prefix self-copies. Across distinct labels, two actual independent
endpoint reindexings realize the entire fixed bank. -/
theorem endMenu_rankZero_uniform_copies
    {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Rank a)) (ha : 0<a) (gap : PrintedWidthTwo (L:=L) a)
    (V : ℕ→Set (Diagram (printedDiagramSpec S) × Diagram (printedDiagramSpec S)))
    (oV : ∀ n,IsOpen (V n)) (dV : ∀ n,Dense (V n)) :
    let D := printedDiagramSpec S
    ∃ C : PrintedCantor→Diagram D→Diagram D,
      (∀ w, Measurable (C w) ∧ ∀ j x y, Prefix D j (C w x) (C w y) ↔ Prefix D j x y) ∧
      ∀ w w' : PrintedCantor, w≠w' → ∀ x y : Diagram D,
        ∃ F G : RawReindexing D, ∀ n, (F.map (C w x),G.map (C w' y))∈V n := by
  let _ : Countable (Rank a) := hc
  let D := printedDiagramSpec S
  let k : Rank a := ⟨0,ha⟩
  have hk : k.1=0 := rfl
  let H := endMenuIndependentZeroHomeo D hk
  let U (n : ℕ) := H ⁻¹' V n
  have oU (n : ℕ) : IsOpen (U n) := (oV n).preimage H.continuous
  have dU (n : ℕ) : Dense (U n) := H.isOpenQuotientMap.dense_preimage_iff.mpr (dV n)
  let _ : ∀ i : PrintedIndependentSite (a:=a) k.1,SecondCountableTopology (i.Fibre D k.1) :=
    endMenuIndependentSecond (S:=S) (k:=k)
  let I := printedIndependentFields D k.1
  let R := endMenuBottomRequests (A:=fun i : PrintedIndependentSite (a:=a) k.1 ↦ i.Fibre D k.1)
    (independentBottomOwners k) (independentBottomFibre S k) (fun n ↦ I.symm ⁻¹' U n)
    (fun n ↦ (oU n).preimage I.symm.continuous)
    (fun n ↦ I.symm.isOpenQuotientMap.dense_preimage_iff.mpr (dU n))
  obtain ⟨Q,hQ,hSupports⟩ := R.one_bottom_code_supports (fun m=>printedLookupPool (Nat.unpair m).1)
    (fun m=>printedLookupPool_open_nonempty _)
  have hPool : ∀ p m n z,m∈printedLookupCylinderPartition p → Q.encode m n z∈printedLookupPool p := by
    intro p m n z hm
    have e : (Nat.unpair m).1=p := hm
    simpa only [e] using hQ m n z
  obtain ⟨tag,htag⟩ := Countable.exists_injective_nat (Rank a)
  let tag' : Rank a↪ℕ := ⟨tag,htag⟩
  obtain ⟨E⟩ := printedAlphabetEnumerators_exist D hc
  obtain ⟨A,hA,hT⟩ := printedStrongLookup_gives_actualTable tag' printedLookupCylinderPartition
    printedLookupCylinderPartition_infinite
  let T := fun r ℓ B=>A (printedLookupKey tag' r ℓ B)
  let C := fun w=>printedConcreteMasterCorpus S hc tag' E (Q.appendLabel w) T
  refine ⟨C,?_,?_⟩
  · intro w
    exact ⟨(printedConcreteMasterCorpus_regular S hc tag' E (Q.appendLabel w) T).1,
      fun j x y↦printedConcreteMasterCorpus_prefix_iff S hc tag' E (Q.appendLabel w) T hT j x y⟩
  · intro w w' hne x y
    let p := H.symm (C w x,C w' y)
    let W (s : Bool) := if s then w' else w
    let X (s : Bool) := if s then y else x
    have hw : Injective W := by
      intro s t h
      cases s <;> cases t
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    have hSide (s : Bool) :
        readSide p s=printedConcreteMasterCorpus S hc tag' E (Q.appendLabel (W s)) T (X s) := by
      have e : readSide p s=(fun b ↦ C (W b) (X b)) s :=
        endMenuIndependentZeroHomeo_symm_side hk (fun b ↦ C (W b) (X b)) s
      exact e
    obtain ⟨hDistinct,hImages,hInjective⟩ :=
      endMenu_labeled_pair_atoms hk p hc tag' E Q A hT W hw X hSide
    have hTrial := endMenu_ordinary_trials_at_zero hk p hc tag' E (fun b ↦ Q.appendLabel (W b)) A hA
      (fun b=>Q.appendLabel_pool (W b) hPool) X hSide
    obtain ⟨r,hr,e,_,hL,hR⟩ := independent_reindexes_fixed_residual p gap hDistinct hTrial U oU
      (endMenuIndependentBottomSections_zero hk p Q hImages hInjective U oU dU hSupports)
      (⋂ n,U n) (fun _ hs=>hs)
    have eL : p.left=C w x := hSide false
    have eR : p.right=C w' y := hSide true
    refine ⟨e false,e true,fun n=>?_⟩
    have hp : H r∈V n := mem_iInter.mp hr n
    change (r.left,r.right)∈V n at hp
    rw [eL] at hL
    rw [eR] at hR
    rwa [hL,hR]

#print axioms endMenu_rankZero_uniform_copies

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
noncomputable section

/-- The independent-copy step is not limited to Borel kernels. It
consumes the actual residual set of disagreeing pairs and nothing
stronger. The pairwise chosen reindexings are not part of the copies. -/
theorem endMenu_rankZero_disjoint_kernel_copies
    {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Rank a)) (ha : 0<a) (gap : PrintedWidthTwo (L:=L) a)
    (K : Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hI : ∀ x x' y y',Prefix (printedDiagramSpec S) a x x' →
      Prefix (printedDiagramSpec S) a y y' → (K x y ↔ K x' y'))
    (hK : {p : Diagram (printedDiagramSpec S)×Diagram (printedDiagramSpec S) | ¬K p.1 p.2}∈residual _) :
    let D := printedDiagramSpec S
    ∃ C : PrintedCantor→Diagram D→Diagram D,
      (∀ w, Measurable (C w) ∧ ∀ j x y, Prefix D j (C w x) (C w y) ↔ Prefix D j x y) ∧
      ∀ w w' : PrintedCantor, w≠w' → ∀ x y : Diagram D, ¬K (C w x) (C w' y) := by
  let D := printedDiagramSpec S
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (Diagram D) := diagramPolish D
  obtain ⟨W,hW,hWG,hWD⟩ := mem_residual.1 hK
  obtain ⟨U,hU,e⟩ := hWG.eq_iInter_nat
  have dU (n : ℕ) : Dense (U n) := hWD.mono (by rw [e]; exact iInter_subset U n)
  obtain ⟨C,hC,hInter⟩ := endMenu_rankZero_uniform_copies S hc ha gap U hU dU
  refine ⟨C,hC,?_⟩
  intro w w' h x y hKxy
  obtain ⟨F,G,hIn⟩ := hInter w w' h x y
  have hBad := (hI _ _ _ _ (F.prefixRelated (C w x) a) (G.prefixRelated (C w' y) a)).mp hKxy
  apply hW (a:=(F.map (C w x),G.map (C w' y))) _ hBad
  rw [e]
  exact mem_iInter.2 hIn

#print axioms endMenu_rankZero_disjoint_kernel_copies

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical Topology
noncomputable section

/-- An actual dense orbit implies the invariant category zero-one law.
Only the Baire property of the tested set is used. -/
private theorem orbitBaire_zero_one {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (A : Set X) (hA : BaireMeasurableSet A)
    (hTrans : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ e : X ≃ₜ X, (∃ x∈U,e x∈V) ∧ ∀ x, x∈A ↔ e x∈A) :
    A∈residual X ∨ Aᶜ∈residual X := by
  obtain ⟨U,hU,eU⟩ := hA.residualEq_isOpen
  by_cases hN : U.Nonempty
  · left
    have hD : Dense U := by
      apply dense_iff_inter_open.2
      intro V hV hVn
      obtain ⟨e,⟨x,hx,hex⟩,hInv⟩ := hTrans U V hU hV hN hVn
      let W := U ∩ e ⁻¹' V
      have hW : IsOpen W := hU.inter (hV.preimage e.continuous)
      have hnW : W.Nonempty := ⟨x,hx,hex⟩
      have hPull : ∀ᶠ y : X in residual X, (e y∈A)=(e y∈U) :=
        (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually eU
      have hGood := eU.and hPull
      obtain ⟨y,hy,hy'⟩ := (dense_of_mem_residual hGood).inter_open_nonempty W hW hnW
      have eA : y∈A ↔ y∈U := Iff.of_eq hy'.1
      have eeA : e y∈A ↔ e y∈U := Iff.of_eq hy'.2
      exact ⟨e y,hy.2,eeA.1 ((hInv y).1 (eA.2 hy.1))⟩
    filter_upwards [residual_of_dense_open hU hD,eU] with x h hx
    exact hx.mpr h
  · right
    have hE : U=∅ := not_nonempty_iff_eq_empty.1 hN
    filter_upwards [eU] with x hx
    have h₀ : x∉U := by simp [hE]
    exact fun h ↦ h₀ (hx.mp h)

private def noPairOpenFamily {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a) :
    PrintedPairOpenFamily.{u,0} S where
  index := Empty
  countable := inferInstance
  pattern := Empty.elim
  split := Empty.elim
  test := fun i ↦ nomatch i
  testOpen := fun i ↦ nomatch i
  testDense := fun i ↦ nomatch i

theorem instantiatedPrintedInterval_widthTwo {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) : PrintedWidthTwo (L := M.L) a := by
  rintro r s ⟨q⟩ ⟨t⟩ h
  have h' := M.spacing q.limit t.limit q.isLimit t.isLimit q.index t.index
  rw [q.atRank,t.atRank] at h'
  exact h' h

/-- Use one fixed printed bottom/payload corpus and then change only its
coordinate reindexing. The exact same point has a dense orbit. -/
theorem printedSingleCorpus_dense_orbit {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a) :
    let D := printedDiagramSpec M.schedule
    ∃ p : Diagram D, ∀ V : Set (Diagram D), IsOpen V → V.Nonempty →
      ∃ F : RawReindexing D, F.map p∈V := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let F : PrintedSingleOpenFamily S := ⟨⟨0,ha⟩,rfl,fun _ ↦ univ,fun _ ↦ isOpen_univ,fun _ ↦ dense_univ⟩
  obtain ⟨tag,E,Q,A,hPool,hF,_,hA,hT⟩ := printedActualCorpus_joint_inputs hc F (noPairOpenFamily S)
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
  have hv (r : Rank a) : Nonempty (D.shape r).Entry := by cases D.shape r <;> infer_instance
  let p : Diagram D×PrintedCantor := (fun r _ ↦ Classical.choice (hv r),
    fun _ ↦ false)
  refine ⟨C p.1,?_⟩
  intro V hV hN
  obtain ⟨R,_,_,_,hr⟩ := printedActualCorpus_parameterized_single_enumeration hc tag E Q A
      hA hPool hT F hF (instantiatedPrintedInterval_widthTwo M) V hV hN
  exact ⟨R p,(hr p).1⟩

/-- Invariant measurable Cantor readouts are residual-constant and the
literal full template reduces into one constant fiber. Only the
checked unary prefix-preserving copy is invoked. -/
theorem printed_profile_full_diagram_copy
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    (f : Diagram (printedDiagramSpec M.schedule)→(ℕ→Bool)) (mf : Measurable f)
    (hI : ∀ x y, Prefix (printedDiagramSpec M.schedule) a x y → f x = f y) :
    let D := printedDiagramSpec M.schedule
    ∃ c : ℕ→Bool, ∃ g : Diagram D→Diagram D, Measurable g ∧
      (∀ x,f (g x)=c) ∧ ∀ x y,Prefix D a x y ↔ Prefix D a (g x) (g y) := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let _ : Countable (Rank a) := hc
  let _ : BorelSpace (Diagram D) := printedDiagram_hasBorel D hc
  let _ : PolishSpace (Diagram D) := diagramPolish D
  obtain ⟨p,hp⟩ := printedSingleCorpus_dense_orbit hc ha M
  have hBits (n : ℕ) : ∃ b : Bool, {x | f x n=b}∈residual (Diagram D) := by
    let A := {x | f x n=true}
    have mA : MeasurableSet A := ((measurable_pi_apply n).comp mf) (measurableSet_singleton true)
    have h := orbitBaire_zero_one A mA.baireMeasurableSet (by
      intro U V hu hv hU hV
      obtain ⟨L,hL⟩ := hp U hu hU
      obtain ⟨R,hR⟩ := hp V hv hV
      let e := L.homeomorph.symm.trans R.homeomorph
      refine ⟨e,⟨L.map p,hL,?_⟩,?_⟩
      · change R.map (L.inverse.map (L.map p))∈V
        rwa [L.mapInverse]
      intro x
      have e₁ := hI x (L.inverse.map x) (L.inverse.prefixRelated x a)
      have e₂ := hI _ _ (R.prefixRelated (L.inverse.map x) a)
      change f x n=true ↔ f (R.map (L.inverse.map x)) n=true
      rw [e₁,e₂])
    rcases h with hs|hs
    · exact ⟨true,hs⟩
    refine ⟨false,?_⟩
    convert hs using 1
    ext x
    change f x n=false ↔ ¬ f x n=true
    cases f x n <;> simp
  choose c hc' using hBits
  have hRes : (⋂ n,{x | f x n=c n})∈residual (Diagram D) := countable_iInter_mem.2 hc'
  obtain ⟨W,hW,hWG,hWD⟩ := mem_residual.1 hRes
  obtain ⟨U,hU,he⟩ := hWG.eq_iInter_nat
  have hUD (i : ℕ) : Dense (U i) := hWD.mono (by rw [he]; exact iInter_subset U i)
  let F : PrintedSingleOpenFamily S := ⟨⟨0,ha⟩,rfl,U,hU,hUD⟩
  obtain ⟨tag,E,Q,A,R,_,_,_,_,_,hg,_,_,hR,hPref⟩ :=
    printedActualCorpus_joint_parameterized_prefix_copy hc F (noPairOpenFamily S)
      (instantiatedPrintedInterval_widthTwo M) univ isOpen_univ (by
        exact ⟨p,mem_univ _⟩)
  let H (x : Diagram D×PrintedCantor) := (R x).map
    (printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x.1)
  let g (x : Diagram D) := H (x,fun _ ↦ false)
  refine ⟨c,g,hg.comp (measurable_id.prodMk measurable_const),?_,fun x y ↦ (hPref a (x,fun _ ↦ false) (y,fun _ ↦ false)).symm⟩
  intro x
  have hx : g x∈W := by
    rw [he]
    exact mem_iInter.2 (hR (x,fun _ ↦ false)).2
  exact funext (fun n ↦ mem_iInter.1 (hW hx) n)

/-- Transport the full constant fibre to an arbitrary standard Borel
presentation of the same actual Friedman--Stanley degree. -/
theorem printed_profile_full_fiber
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    {Z : Type v} [MeasurableSpace Z] (F : Setoid Z)
    (hE : Chapter1.Reduces (FS M.L a).rel F.r ∧ Chapter1.Reduces F.r (FS M.L a).rel)
    (f : Z→(ℕ→Bool)) (mf : Measurable f) (hf : ∀ z z',F.r z z' → f z=f z') :
    ∃ z : Z, ∃ j : Z→{x | f x=f z}, Measurable j ∧
      ∀ x y,F.r x y ↔ F.r (j x).val (j y).val := by
  obtain ⟨⟨p,mp,hp⟩,⟨r,mr,hr⟩⟩ := M.initial a ha le_rfl
  obtain ⟨e,me,he⟩ := hE.1
  obtain ⟨g,mg,hg⟩ := hE.2
  let f₀ := f ∘ e ∘ r
  have m₀ : Measurable f₀ := mf.comp (me.comp mr)
  obtain ⟨c,h,mh,hcst,hh⟩ := printed_profile_full_diagram_copy hc ha M f₀ m₀
    (fun x y hxy ↦ hf _ _ ((he _ _).1 ((hr _ _).1 hxy)))
  let D := printedDiagramSpec M.schedule
  have hv (i : Rank a) : Nonempty (D.shape i).Entry := by cases D.shape i <;> infer_instance
  let d : Diagram D := fun i _ ↦ Classical.choice (hv i)
  let z := e (r (h d))
  let j₀ : Z→Z := e ∘ r ∘ h ∘ p ∘ g
  have mj : Measurable j₀ := me.comp (mr.comp (mh.comp (mp.comp mg)))
  have hj (x : Z) : f (j₀ x)=f z := (hcst (p (g x))).trans (hcst d).symm
  exact ⟨z,fun x ↦ ⟨j₀ x,hj x⟩,mj.subtype_mk,fun x y ↦
    (hg x y).trans ((hp _ _).trans ((hh _ _).trans ((hr _ _).trans (he _ _))))⟩

#print axioms instantiatedPrintedInterval_widthTwo
#print axioms printedSingleCorpus_dense_orbit
#print axioms printed_profile_full_diagram_copy
#print axioms printed_profile_full_fiber

end
end InvariantsUniversality.Chapter4.Interval


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval
noncomputable section

/-- Every residual subset of the literal arbitrary-rank diagram space
contains a Borel copy of its whole full-prefix degree. This is the unary
carrier itself, not a presumed Borel invariant classifier for the subset. -/
theorem printed_residual_contains_full_prefix_copy {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    (A : Set (Diagram (printedDiagramSpec M.schedule)))
    (hA : A∈residual (Diagram (printedDiagramSpec M.schedule))) :
    let D := printedDiagramSpec M.schedule
    ∃ f : Diagram D→Diagram D, Measurable f ∧ (∀ x,f x∈A) ∧
      ∀ x y,Prefix D a x y ↔ Prefix D a (f x) (f y) := by
  let S := M.schedule
  let D := printedDiagramSpec S
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (Diagram D) := diagramPolish D
  let _ : BorelSpace (Diagram D) := printedDiagram_hasBorel D hc
  obtain ⟨W,hW,hWG,hWD⟩ := mem_residual.1 hA
  obtain ⟨U,hU,he⟩ := hWG.eq_iInter_nat
  have hUD (i : ℕ) : Dense (U i) := hWD.mono (by rw [he]; exact iInter_subset U i)
  let F : PrintedSingleOpenFamily S := ⟨⟨0,ha⟩,rfl,U,hU,hUD⟩
  let E0 : PrintedPairOpenFamily.{u,0} S := {
    index := Empty
    countable := inferInstance
    pattern := Empty.elim
    split := Empty.elim
    test := fun i ↦ nomatch i
    testOpen := fun i ↦ nomatch i
    testDense := fun i ↦ nomatch i }
  let p : Diagram D := fun r n ↦ distinctEntry (D.shape r) n
  obtain ⟨tag,E,Q,B,R,_,_,_,_,_,mg,_,_,hR,hPref⟩ :=
    printedActualCorpus_joint_parameterized_prefix_copy hc F E0
      (instantiatedPrintedInterval_widthTwo M) univ isOpen_univ ⟨p,mem_univ _⟩
  let H (x : Diagram D×PrintedCantor) := (R x).map
    (printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B₀=>B (printedLookupKey tag r ℓ B₀)) x.1)
  let f (x : Diagram D) := H (x,fun _ ↦ false)
  refine ⟨f,mg.comp (measurable_id.prodMk measurable_const),?_,?_⟩
  · intro x
    apply hW
    rw [he]
    exact mem_iInter.2 (hR (x,fun _ ↦ false)).2
  · intro x y
    exact (hPref a (x,fun _ ↦ false) (y,fun _ ↦ false)).symm

/-- Analyticity is preserved by genuine measurable pullbacks between
the chosen standard Borel presentations. No Baire-preimage claim
for arbitrary Borel maps is needed. -/
theorem analyticSet_measurable_preimage_endMenu
    {X Y : Type*} [tx : TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [ty : TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X→Y} (mf : Measurable f) {A : Set Y} (hA : AnalyticSet A) :
    AnalyticSet (f ⁻¹' A) := by
  obtain ⟨t,hle,mc,hp⟩ := mf.exists_continuous
  have h := @AnalyticSet.preimage X Y t ty hp _ A hA f mc
  have hId : @Continuous X X t tx id := continuous_id_of_le hle
  have h' := @AnalyticSet.image_of_continuous X t X tx _ h id hId
  have he : id '' (f ⁻¹' A)=(f ⁻¹' A) := by
    ext x
    simp
  rwa [he] at h'

/-- Category zero-one under a dense family of invariant open
transports, in a presentation-independent form. -/
theorem binary_baire_invariance_zero_one {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (A : Set X) (hA : BaireMeasurableSet A)
    (hTrans : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ e : X ≃ₜ X, (∃ x∈U,e x∈V) ∧ ∀ x, x∈A ↔ e x∈A) :
    A∈residual X ∨ Aᶜ∈residual X := by
  obtain ⟨U,hU,eU⟩ := hA.residualEq_isOpen
  by_cases hN : U.Nonempty
  · left
    have hD : Dense U := by
      apply dense_iff_inter_open.2
      intro V hV hVn
      obtain ⟨e,⟨x,hx,hex⟩,hInv⟩ := hTrans U V hU hV hN hVn
      let W := U ∩ e ⁻¹' V
      have hW : IsOpen W := hU.inter (hV.preimage e.continuous)
      have hnW : W.Nonempty := ⟨x,hx,hex⟩
      have hPull : ∀ᶠ y : X in residual X, (e y∈A)=(e y∈U) :=
        (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually eU
      obtain ⟨y,hy,hy'⟩ := (dense_of_mem_residual (eU.and hPull)).inter_open_nonempty W hW hnW
      exact ⟨e y,hy.2,(Iff.of_eq hy'.2).1 ((hInv y).1 ((Iff.of_eq hy'.1).2 hy.1))⟩
    filter_upwards [residual_of_dense_open hU hD,eU] with x h hx
    exact hx.mpr h
  · right
    have hE : U=∅ := not_nonempty_iff_eq_empty.1 hN
    filter_upwards [eU] with x hx
    have h₀ : x∉U := by simp [hE]
    exact fun h ↦ h₀ (hx.mp h)

theorem printed_full_prefix_relation_baire_zero_one {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (ha : 0<a) (M : InstantiatedPrintedIntervalTheorem a)
    (K : Diagram (printedDiagramSpec M.schedule)→Diagram (printedDiagramSpec M.schedule)→Prop)
    (hK : BaireMeasurableSet {p : Diagram (printedDiagramSpec M.schedule)×Diagram (printedDiagramSpec M.schedule) |
        K p.1 p.2})
    (hI : ∀ x x' y y',Prefix (printedDiagramSpec M.schedule) a x x' →
      Prefix (printedDiagramSpec M.schedule) a y y' → (K x y ↔ K x' y')) :
    let D := printedDiagramSpec M.schedule
    let A := {p : Diagram D×Diagram D | K p.1 p.2}
    A∈residual (Diagram D×Diagram D) ∨ Aᶜ∈residual (Diagram D×Diagram D) := by
  let D := printedDiagramSpec M.schedule
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (Diagram D) := diagramPolish D
  obtain ⟨p,hp⟩ := printedSingleCorpus_dense_orbit hc ha M
  let A := {p : Diagram D×Diagram D | K p.1 p.2}
  have hP (U : Set (Diagram D×Diagram D)) (hU : IsOpen U) (hN : U.Nonempty) :
      ∃ F G : RawReindexing D,(F.map p,G.map p)∈U := by
    obtain ⟨⟨x,y⟩,hxy⟩ := hN
    have hm : U∈𝓝 (x,y) := hU.mem_nhds hxy
    rw [nhds_prod_eq,Filter.mem_prod_iff] at hm
    obtain ⟨s,hs,t,ht,hst⟩ := hm
    obtain ⟨F,hF⟩ := hp (interior s) isOpen_interior ⟨x,mem_interior_iff_mem_nhds.2 hs⟩
    obtain ⟨G,hG⟩ := hp (interior t) isOpen_interior ⟨y,mem_interior_iff_mem_nhds.2 ht⟩
    exact ⟨F,G,hst ⟨interior_subset hF,interior_subset hG⟩⟩
  apply binary_baire_invariance_zero_one A hK
  intro U V hU hV hu hv
  obtain ⟨F,G,hU'⟩ := hP U hU hu
  obtain ⟨F',G',hV'⟩ := hP V hV hv
  let e := (F.homeomorph.symm.trans F'.homeomorph).prodCongr
    (G.homeomorph.symm.trans G'.homeomorph)
  refine ⟨e,⟨(F.map p,G.map p),hU',?_⟩,?_⟩
  · change (F'.map (F.inverse.map (F.map p)),G'.map (G.inverse.map (G.map p)))∈V
    rwa [F.mapInverse,G.mapInverse]
  · intro z
    let E := prefixEquivalence M.L hc D a
    have hF := E.trans (F.inverse.prefixRelated z.1 a) (F'.prefixRelated (F.inverse.map z.1) a)
    have hG := E.trans (G.inverse.prefixRelated z.2 a) (G'.prefixRelated (G.inverse.map z.2) a)
    exact hI _ _ _ _ hF hG

#print axioms printed_residual_contains_full_prefix_copy
#print axioms analyticSet_measurable_preimage_endMenu
#print axioms printed_full_prefix_relation_baire_zero_one

end
end InvariantsUniversality.Chapter4.Interval


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval
noncomputable section

/-- The kernel dichotomy needed by the positive-score theorem. Either
one joint kernel class carries the literal full degree, or some kernel
already disagrees on residual independent raw pairs at rank zero.
Only a unary carrier is used to eliminate the first case. -/
theorem printed_analytic_kernel_zero_cut_dichotomy
    {b : Ordinal.{u}} (hc : Countable (Iio b)) (hb : 0<b) (M : InstantiatedPrintedIntervalTheorem b)
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {J : Type w} [Countable J] (F : Setoid X) (K : J→Setoid X)
    (hAnalytic : ∀ j,AnalyticSet {p : X×X | (K j).r p.1 p.2})
    (hExt : ∀ j x y,F.r x y → (K j).r x y)
    (φ : Diagram (printedDiagramSpec M.schedule)→X) (mφ : Measurable φ)
    (hφ : ∀ x y,Prefix (printedDiagramSpec M.schedule) b x y ↔ F.r (φ x) (φ y)) :
    let D := printedDiagramSpec M.schedule
    (∃ Ψ : Diagram D→X,Measurable Ψ ∧ (∀ x,Ψ x∈range φ) ∧
      (∀ x y,Prefix D b x y ↔ F.r (Ψ x) (Ψ y)) ∧
      ∀ j x y,(K j).r (Ψ x) (Ψ y)) ∨
    ∃ j, {p : Diagram D×Diagram D | ¬(K j).r (φ p.1) (φ p.2)}∈residual _ := by
  let D := printedDiagramSpec M.schedule
  let _ : Countable (Rank b) := hc
  let _ : BorelSpace (Diagram D) := printedDiagram_hasBorel D hc
  let _ : PolishSpace (Diagram D) := diagramPolish D
  let _ : Nonempty (Diagram D) := ⟨fun r n ↦ distinctEntry (D.shape r) n⟩
  let A (j : J) := {p : Diagram D×Diagram D | (K j).r (φ p.1) (φ p.2)}
  have hZero (j : J) : A j∈residual _ ∨ (A j)ᶜ∈residual _ := by
    have hA : AnalyticSet (A j) :=
      analyticSet_measurable_preimage_endMenu ((mφ.comp measurable_fst).prodMk (mφ.comp measurable_snd)) (hAnalytic j)
    refine printed_full_prefix_relation_baire_zero_one hc hb M (fun x y ↦ (K j).r (φ x) (φ y)) (AnalyticBaire.analytic_baire hA) ?_
    intro x x' y y' hx hy
    have hX := hExt j _ _ ((hφ x x').1 hx)
    have hY := hExt j _ _ ((hφ y y').1 hy)
    constructor
    · intro h
      exact (K j).trans ((K j).symm hX) ((K j).trans h hY)
    · intro h
      exact (K j).trans hX ((K j).trans h ((K j).symm hY))
  by_cases h : ∀ j,A j∈residual _
  · left
    have hSec (j : J) : ∀ᶠ x : Diagram D in residual _,{y : Diagram D | (x,y)∈A j}∈residual _ :=
      eventually_comeager_sections (h j)
    have hd : Dense {x : Diagram D | ∀ j,{y : Diagram D | (x,y)∈A j}∈residual _} :=
      dense_of_mem_residual (eventually_countable_forall.2 hSec)
    obtain ⟨x,hx⟩ := hd.nonempty
    have hAll : (⋂ j,{y : Diagram D | (x,y)∈A j})∈residual _ := countable_iInter_mem.2 hx
    obtain ⟨g,mg,hg,hF⟩ := printed_residual_contains_full_prefix_copy hc hb M _ hAll
    refine ⟨φ∘g,mφ.comp mg,fun y ↦ ⟨g y,rfl⟩,fun y z ↦ (hF y z).trans (hφ (g y) (g z)),?_⟩
    intro j y z
    exact (K j).trans ((K j).symm (mem_iInter.1 (hg y) j)) (mem_iInter.1 (hg z) j)
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact Or.inr ⟨j,(hZero j).resolve_left hj⟩

/-- A genuine analytic kernel on the original presentation, not just
a Borel graph, becomes generically separating on some observed index
if no jointly constant full-rank copy exists. -/
theorem printed_analytic_kernel_has_generic_separation
    {b : Ordinal.{u}} (hc : Countable (Iio b)) (hb : 0<b) (M : InstantiatedPrintedIntervalTheorem b)
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {J : Type w} [Countable J] (F : Setoid X) (K : J→Setoid X)
    (hAnalytic : ∀ j,AnalyticSet {p : X×X | (K j).r p.1 p.2})
    (hExt : ∀ j x y,F.r x y → (K j).r x y)
    (φ : Diagram (printedDiagramSpec M.schedule)→X) (mφ : Measurable φ)
    (hφ : ∀ x y,Prefix (printedDiagramSpec M.schedule) b x y ↔ F.r (φ x) (φ y))
    (hNo : ¬∃ Ψ : Diagram (printedDiagramSpec M.schedule)→X,Measurable Ψ ∧
      (∀ x y,Prefix (printedDiagramSpec M.schedule) b x y ↔ F.r (Ψ x) (Ψ y)) ∧
      ∀ j x y,(K j).r (Ψ x) (Ψ y)) :
    ∃ j,{p : Diagram (printedDiagramSpec M.schedule)×Diagram (printedDiagramSpec M.schedule) |
        ¬(K j).r (φ p.1) (φ p.2)}∈residual _ := by
  rcases printed_analytic_kernel_zero_cut_dichotomy hc hb M F K hAnalytic hExt φ mφ hφ with hg|h
  · obtain ⟨Ψ,mΨ,_,hb,ht⟩ := hg
    exact (hNo ⟨Ψ,mΨ,hb,ht⟩).elim
  · exact h

#print axioms printed_analytic_kernel_zero_cut_dichotomy
#print axioms printed_analytic_kernel_has_generic_separation

end
end InvariantsUniversality.Chapter4.Interval


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology


namespace InvariantsUniversality.Chapter4.Interval
open IndependentMatching
noncomputable section

abbrev endMenuActualDiagram {b : Ordinal.{u}} (hc : Countable (Iio b)) :=
  Diagram (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule)

theorem endMenu_continuum_cardinal : Cardinal.mk PrintedCantor=Cardinal.continuum := by
  rw [show PrintedCantor=(ℕ→Bool) from rfl, Cardinal.mk_arrow,Cardinal.mk_bool,Cardinal.mk_nat]
  simp only [Cardinal.lift_id,Cardinal.continuum]

theorem endMenu_analytic_disjoint_full_copies
    {b : Ordinal.{u}} (hc : Countable (Iio b)) (hb : 0<b)
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {J : Type w} [Countable J] (F : Setoid X) (K : J→Setoid X)
    (hAnalytic : ∀ j,AnalyticSet {p : X×X | (K j).r p.1 p.2})
    (hExt : ∀ j x y,F.r x y → (K j).r x y)
    (φ : endMenuActualDiagram hc→X) (mφ : Measurable φ)
    (hφ : ∀ x y,Prefix (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule) b x y ↔ F.r (φ x) (φ y))
    (hNo : ¬∃ Ψ : endMenuActualDiagram hc→X,Measurable Ψ ∧
      (∀ x y,Prefix (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule) b x y ↔ F.r (Ψ x) (Ψ y)) ∧
      ∀ j x y,(K j).r (Ψ x) (Ψ y)) :
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule
    ∃ (j : J) (g : PrintedCantor→Diagram D→X),
      (∀ w,Measurable (g w) ∧ (∀ x,g w x∈range φ) ∧
        (∀ x y,Prefix D b x y ↔ F.r (g w x) (g w y))) ∧
      ∀ w w' : PrintedCantor,w≠w' → ∀ x y, ¬(K j).r (g w x) (g w' y) := by
  let M := instantiatedPrintedIntervalTheorem b hc
  let D := printedDiagramSpec M.schedule
  obtain ⟨j,hj⟩ := printed_analytic_kernel_has_generic_separation hc hb M F K hAnalytic hExt φ mφ hφ hNo
  have hInv (x x' y y' : Diagram D) (hx : Prefix D b x x') (hy : Prefix D b y y') :
      (K j).r (φ x) (φ y) ↔ (K j).r (φ x') (φ y') := by
    have hX := hExt j _ _ ((hφ x x').1 hx)
    have hY := hExt j _ _ ((hφ y y').1 hy)
    exact ⟨fun h ↦ (K j).trans ((K j).symm hX) ((K j).trans h hY),
      fun h ↦ (K j).trans hX ((K j).trans h ((K j).symm hY))⟩
  obtain ⟨C,hC,hCross⟩ := endMenu_rankZero_disjoint_kernel_copies M.schedule hc hb
    (instantiatedPrintedInterval_widthTwo M) (fun x y↦(K j).r (φ x) (φ y)) hInv hj
  refine ⟨j,fun w x↦φ (C w x),?_,hCross⟩
  intro w
  exact ⟨mφ.comp (hC w).1,fun x↦⟨C w x,rfl⟩,
    fun x y↦((hC w).2 b x y).symm.trans (hφ (C w x) (C w y))⟩

#print axioms endMenu_analytic_disjoint_full_copies
#print axioms endMenu_continuum_cardinal

end
end InvariantsUniversality.Chapter4.Interval


open Set Function MeasureTheory Cardinal
open scoped ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
noncomputable section

variable {T : Type u} {X : Type v} {Ω : Type w} [MeasurableSpace Ω]

def positiveCopyLabels (A : T→X→Set Ω) (τ : Measure Ω) : Set T :=
  {t | ∃ x,0<τ (A t x)}

theorem positiveCopyLabels_countable (A : T→X→Set Ω)
    (mA : ∀ t x,MeasurableSet (A t x))
    (dA : ∀ t t' : T,t≠t' → ∀ x y,Disjoint (A t x) (A t' y))
    (τ : Measure Ω) [IsFiniteMeasure τ] :
    (positiveCopyLabels A τ).Countable := by
  let P := positiveCopyLabels A τ
  choose x hx using fun t : P ↦ t.property
  have hs := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=τ) (As:=fun t : P ↦ A t.1 (x t))
    (fun t ↦ mA t.1 (x t)) (fun s t h ↦ dA s.1 t.1 (Subtype.val_injective.ne h) (x s) (x t))
  have e : {t : P | 0<τ (A t.1 (x t))}=Set.univ := Set.eq_univ_of_forall hx
  exact countable_univ_iff.1 (e ▸ hs)

theorem endMenu_avoids_fewer_than_label_cardinal {ι : Type z} (A : T→X→Set Ω)
    (mA : ∀ t x,MeasurableSet (A t x))
    (dA : ∀ t t' : T,t≠t' → ∀ x y,Disjoint (A t x) (A t' y))
    (τ : ι→Measure Ω) (fτ : ∀ i,IsFiniteMeasure (τ i))
    (hUncount : ℵ₀ < #T) (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{z} #T) :
    ∃ t : T,∀ i x,τ i (A t x)=0 := by
  let P := fun i ↦ positiveCopyLabels A (τ i)
  have hc (i : ι) : Cardinal.lift.{z} #(P i) ≤ ℵ₀ := by
    let _ := fτ i
    rw [← Cardinal.lift_aleph0.{z,u},Cardinal.lift_le]
    exact Cardinal.le_aleph0_iff_set_countable.2 (positiveCopyLabels_countable A mA dA (τ i))
  have hU : Cardinal.lift.{z} #(⋃ i,P i) < Cardinal.lift.{z} #T := calc
    Cardinal.lift.{z} #(⋃ i,P i) ≤ Cardinal.lift.{u} #ι * ⨆ i,Cardinal.lift.{z} #(P i) :=
      Cardinal.mk_iUnion_le_lift P
    _ ≤ Cardinal.lift.{u} #ι * ℵ₀ := mul_le_mul_right (ciSup_le' hc) _
    _ ≤ max (Cardinal.lift.{u} #ι) ℵ₀ := Cardinal.mul_le_max_of_aleph0_le_right le_rfl
    _ < Cardinal.lift.{z} #T := max_lt hι (by
      rw [← Cardinal.lift_aleph0.{z,u},Cardinal.lift_lt]
      exact hUncount)
  have hProper : (⋃ i,P i)≠Set.univ := by
    intro e
    rw [e,Cardinal.mk_univ] at hU
    exact hU.false
  obtain ⟨t,ht⟩ := nonempty_compl.2 hProper
  refine ⟨t,fun i x ↦ ?_⟩
  apply nonpos_iff_eq_zero.1
  by_contra hh
  exact ht (mem_iUnion.mpr ⟨i,x,lt_of_not_ge hh⟩)

def normalizedTV (μ ν : Measure Ω) : ℝ≥0∞ :=
  ⨆ A : {s : Set Ω // MeasurableSet s},max (μ A.val-ν A.val) (ν A.val-μ A.val)

theorem measure_le_normalizedTV_of_null {μ ν : Measure Ω} {A : Set Ω}
    (mA : MeasurableSet A) (hν : ν A=0) : μ A≤normalizedTV μ ν := by
  have h := le_iSup (fun A : {s : Set Ω // MeasurableSet s} ↦
    max (μ A.val-ν A.val) (ν A.val-μ A.val)) ⟨A,mA⟩
  simpa [normalizedTV,hν] using h

theorem endMenu_avoids_small_TV_dense_family {ι : Type z} (A : T→X→Set Ω)
    (mA : ∀ t x,MeasurableSet (A t x))
    (dA : ∀ t t' : T,t≠t' → ∀ x y,Disjoint (A t x) (A t' y))
    (τ : ι→Measure Ω) (fτ : ∀ i,IsFiniteMeasure (τ i))
    (hUncount : ℵ₀ < #T) (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{z} #T)
    (M : Set (Measure Ω))
    (hDense : ∀ μ∈M,∀ ε : ℝ≥0∞,0<ε → ∃ i,normalizedTV μ (τ i)<ε) :
    ∃ t : T,∀ μ∈M,∀ x,μ (A t x)=0 := by
  obtain ⟨t,ht⟩ := endMenu_avoids_fewer_than_label_cardinal A mA dA τ fτ hUncount hι
  refine ⟨t,?_⟩
  intro μ hμ x
  apply nonpos_iff_eq_zero.1
  by_contra hh
  obtain ⟨i,hi⟩ := hDense μ hμ (μ (A t x)) (lt_of_not_ge hh)
  exact (not_le_of_gt hi) (measure_le_normalizedTV_of_null (mA t x) (ht i x))

theorem endMenu_avoids_small_dominated_family {ι : Type z} (A : T→X→Set Ω)
    (mA : ∀ t x,MeasurableSet (A t x))
    (dA : ∀ t t' : T,t≠t' → ∀ x y,Disjoint (A t x) (A t' y))
    (τ : ι→Measure Ω) (fτ : ∀ i,IsFiniteMeasure (τ i))
    (hUncount : ℵ₀ < #T) (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{z} #T)
    (M : ι→Set (Measure Ω)) (hM : ∀ i μ,μ∈M i → μ≪τ i) :
    ∃ t : T,∀ μ∈⋃ i,M i,∀ x,μ (A t x)=0 := by
  obtain ⟨t,ht⟩ := endMenu_avoids_fewer_than_label_cardinal A mA dA τ fτ hUncount hι
  refine ⟨t,?_⟩
  intro μ hμ x
  obtain ⟨i,hi⟩ := mem_iUnion.1 hμ
  exact hM i μ hi (ht i x)

#print axioms endMenu_avoids_small_TV_dense_family
#print axioms endMenu_avoids_small_dominated_family

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
noncomputable section

/-- Failure-side fixed-menu conclusion, with all prescribed class
observations analytic and every actual scoring event measurable.
The ordinal premises are the failed-cut family's no-joint-class
consequence, not the canonization theorem as an extra premise. -/
theorem endMenu_failure_every_copy
    {b : Ordinal.{u}} (hc : Countable (Iio b)) (hb : 0<b)
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {J : Type w} [Countable J] (F : Setoid X) (K : J→Setoid X)
    (hAnalytic : ∀ j,AnalyticSet {p : X×X | (K j).r p.1 p.2})
    (hExt : ∀ j x y,F.r x y → (K j).r x y)
    (φ : endMenuActualDiagram hc→X) (mφ : Measurable φ)
    (hφ : ∀ x y,Prefix (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule) b x y ↔ F.r (φ x) (φ y))
    (hNo : ¬∃ Ψ : endMenuActualDiagram hc→X,Measurable Ψ ∧
      (∀ x y,Prefix (printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule) b x y ↔ F.r (Ψ x) (Ψ y)) ∧
      ∀ j x y,(K j).r (Ψ x) (Ψ y))
    {Y : Type s} [MeasurableSpace Y]
    (A : J→X→Set Y) (mA : ∀ j x,MeasurableSet (A j x))
    (sep : ∀ j x y,¬(K j).r x y → Disjoint (A j x) (A j y)) :
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule
    ∃ (j : J) (g : PrintedCantor→Diagram D→X),
      (∀ w,Measurable (g w) ∧ (∀ x,g w x∈range φ) ∧
        (∀ x y,Prefix D b x y ↔ F.r (g w x) (g w y))) ∧
      (∀ w w' : PrintedCantor,w≠w' → ∀ x y, Disjoint (A j (g w x)) (A j (g w' y))) ∧
      (∀ (ι : Type z) (τ : ι→Measure Y),Cardinal.mk ι<Cardinal.continuum →
        (∀ i,IsFiniteMeasure (τ i)) →
        ∀ M : Set (Measure Y),
          (∀ μ∈M,∀ ε : ℝ≥0∞,0<ε → ∃ i,normalizedTV μ (τ i)<ε) →
          ∃ w,∀ μ∈M,∀ x,μ (A j (g w x))=0) ∧
      (∀ (ι : Type z) (τ : ι→Measure Y),Cardinal.mk ι<Cardinal.continuum →
        (∀ i,IsFiniteMeasure (τ i)) →
        ∀ M : ι→Set (Measure Y),(∀ i μ,μ∈M i → μ≪τ i) →
          ∃ w,∀ μ∈⋃ i,M i,∀ x,μ (A j (g w x))=0) := by
  obtain ⟨j,g,hg,hCross⟩ := endMenu_analytic_disjoint_full_copies hc hb F K hAnalytic hExt φ mφ hφ hNo
  let B := fun w x ↦ A j (g w x)
  have mB (w : PrintedCantor) (x : endMenuActualDiagram hc) : MeasurableSet (B w x) := mA j _
  have dB (w w' : PrintedCantor) (h : w≠w') (x y : endMenuActualDiagram hc) :
      Disjoint (B w x) (B w' y) := sep _ _ _ (hCross w w' h x y)
  have hLarge : ℵ₀ < Cardinal.mk PrintedCantor := endMenu_continuum_cardinal ▸ Cardinal.aleph0_lt_continuum
  have liftSmall (ι : Type z) (hi : Cardinal.mk ι<Cardinal.continuum) :
      Cardinal.lift.{0} (Cardinal.mk ι)<Cardinal.lift.{z} (Cardinal.mk PrintedCantor) := by
    simpa only [endMenu_continuum_cardinal,Cardinal.lift_continuum,Cardinal.lift_uzero] using hi
  refine ⟨j,g,hg,dB,?_,?_⟩
  · intro ι τ hι hτ M hM
    exact endMenu_avoids_small_TV_dense_family B mB dB τ hτ hLarge (liftSmall ι hι) M hM
  · intro ι τ hι hτ M hM
    exact endMenu_avoids_small_dominated_family B mB dB τ hτ hLarge (liftSmall ι hι) M hM

#print axioms endMenu_failure_every_copy

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section

/-- This is the ordinal premise of the printed end:menu, with the
sharp Borel kernels generated by the original conditional-upper
construction, not supplied as an extra assumption. -/
theorem endMenu_ordinal_failure_kernels
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hback : Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel)
    (hfail : ¬∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ K : J→Setoid X,
      (∀ j,MeasurableSet {p : X×X | (K j).r p.1 p.2}) ∧
      (∀ j x y,F.r x y → (K j).r x y) ∧
      Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r) ∧
      ¬∃ Ψ : Diagram D→X,Measurable Ψ ∧
        (∀ x y,Prefix D b x y ↔ F.r (Ψ x) (Ψ y)) ∧
        ∀ j x y,(K j).r (Ψ x) (Ψ y) := by
  let M := instantiatedPrintedIntervalTheorem a hc
  let hcB := countableOrdinalDown hc hb
  let N := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec N.schedule
  have ha : 0<a := hb₀.trans_le hb
  have strict : FSStrictBelow (a:=a) M.L := by
    intro s t _ hst ht
    exact InvariantsUniversality.Chapter4.VirtualBaire.fs_strict_of_lt M.L (countableOrdinalDown hc ht) hst
  have hn : ¬ Chapter1.Reduces (FS M.L b).rel
      (IntervalCode M.L (ResidualCut a M.L S T Q Set.univ)).rel := fun h ↦
    hfail ((conditional_positive_target_arithmetic M.L hc strict S T Q hQ Set.univ b hb₀ hb).mp h)
  obtain ⟨K,hK,mK,hRule,hUpper⟩ := actual_conditional_upper hc ha M F.r S T Q hQ hback Set.univ
  let K₀ (i : J) : Setoid X := ⟨K i,hK.equivalence i⟩
  refine ⟨K₀,mK,hK.coarser,hRule,?_⟩
  rintro ⟨φ,mφ,hφ,hClass⟩
  let p : Diagram D := fun r n↦distinctEntry (D.shape r) n
  let A := Chapter1.pointClass (Chapter1.joint K Set.univ) (φ p)
  let φ' (u : Diagram D) : A := ⟨φ u,fun i _↦hClass i p u⟩
  have hP : Chapter1.Reduces (Prefix D b) (Chapter1.restrictRel F.r A) :=
    ⟨φ',mφ.subtype_mk,fun x y↦ hφ x y⟩
  have hFS : Chapter1.Reduces (FS M.L b).rel (FS N.L b).rel := fsChangeLadders M.L N.L b hcB
  have hFS' : Chapter1.Reduces (FS N.L b).rel (Prefix D b) := (N.initial b hb₀ le_rfl).1
  exact hn (hFS.trans (hFS'.trans (hP.trans (hUpper (φ p)))))

#print axioms endMenu_ordinal_failure_kernels

end
end InvariantsUniversality.Chapter18


open Set Function MeasureTheory
open scoped ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section


variable {X : Type u} [MeasurableSpace X]

/-- The actual reward in the book: the XOR of the two observations is
a Borel code of some point in the parameter's kernel class. -/
def endMenuHaarEvent (K : Setoid X) (e : X→FairTape) (x : X) : Set (FairTape×FairTape) :=
  xorDifference ⁻¹' (e '' {y | K.r x y})

theorem endMenuHaarEvent_measurable
    (K : Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : MeasurableSet {p : X×X | K.r p.1 p.2}) (x : X) :
    MeasurableSet (endMenuHaarEvent K e x) := by
  have mS : MeasurableSet {y | K.r x y} := (measurable_const.prodMk measurable_id) mK
  exact measurable_xorDifference (he.measurableSet_image.2 mS)

omit [MeasurableSpace X] in
theorem endMenuHaarEvent_disjoint
    (K : Setoid X) (e : X→FairTape) (he : Injective e) {x y : X} (h : ¬K.r x y) :
    Disjoint (endMenuHaarEvent K e x) (endMenuHaarEvent K e y) := by
  apply Set.disjoint_left.2
  intro p hp hq
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hq
  have e₀ := he (ea.trans eb.symm)
  exact h (K.trans ha (K.symm (e₀.symm ▸ hb)))

/-- Every index uses the same explicitly indexed continuum menu, not
merely a cardinality bound on an unspecified choice of optimizers. -/
def endMenuHaarLaw (t : FairTape) : Measure (FairTape×FairTape) :=
  ((Measure.dirac t).prod (fair ℕ)).map replayShift

theorem endMenuHaarLaw_marginals (t : FairTape) :
    (endMenuHaarLaw t).fst=fair ℕ ∧ (endMenuHaarLaw t).snd=fair ℕ :=
  replayShift_both_fair (Measure.dirac t)

theorem endMenuHaarLaw_optimal
    (K : Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : MeasurableSet {p : X×X | K.r p.1 p.2}) (x y : X) (h : K.r x y) :
    endMenuHaarLaw (e y) (endMenuHaarEvent K e x)=1 := by
  let B := e '' {y | K.r x y}
  have hB : e y∈B := ⟨y,h,rfl⟩
  have e₀ : replayShift ⁻¹' endMenuHaarEvent K e x=B ×ˢ Set.univ := by
    ext z
    change xorDifference (replayShift z)∈B ↔ z∈B ×ˢ Set.univ
    rw [xorDifference_replayShift]
    simp
  unfold endMenuHaarLaw
  rw [Measure.map_apply measurable_replayShift (endMenuHaarEvent_measurable K e he mK x),e₀,
    Measure.prod_prod,Measure.dirac_apply_of_mem hB,measure_univ,mul_one]

/-- One fixed Borel real encoding of the entire original parameter
space; this does not classify the kernel classes. -/
theorem endMenuHaar_ambient_code (Y : Type*) [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : ∃ e : Y→FairTape,MeasurableEmbedding e := by
  classical
  obtain ⟨B,hCount,_,hBasis⟩ := TopologicalSpace.exists_countable_basis Y
  have hC : (insert (Set.univ : Set Y) B).Countable := hCount.insert _
  obtain ⟨U,eU⟩ := hC.exists_eq_range ⟨Set.univ,mem_insert _ _⟩
  let e (y : Y) (n : ℕ) : Bool := if y∈U n then true else false
  have me : Measurable e := by
    apply measurable_pi_iff.2
    intro n
    have hM : MeasurableSet (U n) := by
      have h := (show U n ∈ Set.range U from mem_range_self n)
      rw [← eU] at h
      rcases mem_insert_iff.1 h with eq|hh
      · rw [eq]; exact MeasurableSet.univ
      · exact (hBasis.isOpen hh).measurableSet
    exact measurable_const.ite hM measurable_const
  refine ⟨e,me.measurableEmbedding ?_⟩
  intro x y hh
  by_contra hne
  obtain ⟨O,hO,hxO,hSub⟩ := hBasis.exists_subset_of_mem_open
    (show x∈({y} : Set Y)ᶜ from hne) isOpen_compl_singleton
  have hU : O∈Set.range U := eU ▸ mem_insert_of_mem _ hO
  obtain ⟨n,rfl⟩ := hU
  have hy : y∉U n := fun h ↦ hSub h rfl
  have hd := congrFun hh n
  simp [e,hxO,hy] at hd

#print axioms endMenuHaar_ambient_code
#print axioms endMenuHaarLaw_optimal
#print axioms endMenuHaarEvent_disjoint

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section

abbrev endMenuFairPair := FairTape×FairTape

def EndMenuFixedCopyTail {b : Ordinal.{u}} (hc : Countable (Iio b))
    {X : Type f} [MeasurableSpace X] (F : Setoid X) {J : Type v} (A : J→X→Set endMenuFairPair)
    (φ : endMenuActualDiagram hc→X) : Prop :=
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule
  ∃ (j : J) (g : PrintedCantor→Diagram D→X),
    (∀ w,Measurable (g w) ∧ (∀ x,g w x∈range φ) ∧
      (∀ x y,Prefix D b x y ↔ F.r (g w x) (g w y))) ∧
    (∀ w w' : PrintedCantor,w≠w' → ∀ x y, Disjoint (A j (g w x)) (A j (g w' y))) ∧
    (∀ (ι : Type m) (τ : ι→Measure endMenuFairPair),Cardinal.mk ι<Cardinal.continuum →
      (∀ i,IsFiniteMeasure (τ i)) →
      ∀ M : Set (Measure endMenuFairPair),
        (∀ μ∈M,∀ ε : ℝ≥0∞,0<ε → ∃ i,normalizedTV μ (τ i)<ε) →
        ∃ w,∀ μ∈M,∀ x,μ (A j (g w x))=0) ∧
    (∀ (ι : Type m) (τ : ι→Measure endMenuFairPair),Cardinal.mk ι<Cardinal.continuum →
      (∀ i,IsFiniteMeasure (τ i)) →
      ∀ M : ι→Set (Measure endMenuFairPair),(∀ i μ,μ∈M i → μ≪τ i) →
        ∃ w,∀ μ∈⋃ i,M i,∀ x,μ (A j (g w x))=0)

set_option maxHeartbeats 2000000 in
/-- Failure of the original ordinal inequality produces the literal
Haar experiments of end:menu. One actual code is fixed initially,
then every original copy admits the entire continuum, small TV and
domination conclusions. Each class has its own pointwise score-one
translation and the common continuum menu consists of actual
couplings of the two prescribed fair laws. -/
theorem endMenu_failed_ordinal_Haar_every_copy
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hback : Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel)
    (hfail : ¬∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (K : J→Setoid X) (e : X→FairTape),
      MeasurableEmbedding e ∧
      (∀ j,MeasurableSet {p : X×X | (K j).r p.1 p.2}) ∧
      (∀ j x y,F.r x y → (K j).r x y) ∧
      Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r) ∧
      (∀ j x y,(K j).r x y → endMenuHaarLaw (e y) (endMenuHaarEvent (K j) e x)=1) ∧
      (∀ t,(endMenuHaarLaw t).fst=fair ℕ ∧ (endMenuHaarLaw t).snd=fair ℕ) ∧
      ∀ (φ : Diagram D→X),Measurable φ →
        (∀ x y,Prefix D b x y ↔ F.r (φ x) (φ y)) →
        EndMenuFixedCopyTail.{u,v,f,m} hcB F (fun j=>endMenuHaarEvent (K j) e) φ := by
  let hcB := countableOrdinalDown hc hb
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
  obtain ⟨K,mK,hK,hRule,hNo⟩ := endMenu_ordinal_failure_kernels hc hb₀ hb S T Q hQ F hback hfail
  obtain ⟨e,he⟩ := endMenuHaar_ambient_code X
  refine ⟨K,e,he,mK,hK,hRule,fun j x y h↦endMenuHaarLaw_optimal (K j) e he (mK j) x y h,
    endMenuHaarLaw_marginals,?_⟩
  intro φ mφ hφ
  exact endMenu_failure_every_copy hcB hb₀ F K
    (fun j↦(mK j).analyticSet) hK φ mφ hφ hNo (fun j=>endMenuHaarEvent (K j) e)
    (fun j=>endMenuHaarEvent_measurable (K j) e he (mK j))
    (fun j _ _ hh=>endMenuHaarEvent_disjoint (K j) e he.injective hh)

#print axioms endMenu_failed_ordinal_Haar_every_copy

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

def endMenuLiftedFS (L : LadderSystem.{u}) (a : Ordinal.{u}) :
    Setoid (ULift.{f} (FS L a).carrier) where
  r x y := (FS L a).rel x.down y.down
  iseqv := ⟨fun x↦(FS L a).equiv.refl x.down,fun h↦(FS L a).equiv.symm h,
    fun h k↦(FS L a).equiv.trans h k⟩

theorem endMenuLiftedFS_prime {b : Ordinal.{u}} (hc : Countable (Iio b)) (hb : 0<b)
    (M : InstantiatedPrintedIntervalTheorem b) :
    PrimeToEquality (endMenuLiftedFS.{u,f} M.L b) := by
  let G := endMenuLiftedFS.{u,f} M.L b
  have hEq : Chapter1.Reduces (FS M.L b).rel G.r ∧ Chapter1.Reduces G.r (FS M.L b).rel :=
    ⟨⟨ULift.up,measurable_up,fun _ _↦Iff.rfl⟩,⟨ULift.down,measurable_down,fun _ _↦Iff.rfl⟩⟩
  intro c mc hC
  obtain ⟨z,g,mg,hg⟩ := printed_profile_full_fiber hc hb M G hEq c mc hC
  exact ⟨⟨fun x↦(g x).val,measurable_subtype_coe.comp mg,fun x y↦(hg x y).symm⟩,
    fun x y↦(g x).property.trans (g y).property.symm⟩

def endMenuPullExperiment {Z X : Type f} [MeasurableSpace Z] [MeasurableSpace X]
    {G : Setoid Z} {F : Setoid X} (g : BorelRelCopy G F)
    (A : LocalExperiment.{f,m} X F) : LocalExperiment.{f,m} Z G where
  Space := A.Space
  Q := A.Q
  S := (fun p : Z×A.Space=> (g.run p.1,p.2)) ⁻¹' A.S
  p₀ := A.p₀
  p₀Q := A.p₀Q
  prob := A.prob
  localSolve Y _ H r μ _ := by
    let gr : BorelRelCopy H F :=
      ⟨g.run∘r.run,g.b.comp r.b,fun x y↦(g.rel (r.run x) (r.run y)).trans (r.rel x y)⟩
    exact A.localSolve Y H gr μ

theorem endMenu_fixed_laws_on_given_joint_class
    {Z X : Type f} [MeasurableSpace Z] [MeasurableSpace X] {J : Type v} [Countable J]
    {G : Setoid Z} {F : Setoid X} (prime : PrimeToEquality G)
    (g : BorelRelCopy G F) (K : J→Setoid X) (a : X)
    (hClass : ∀ j x,(K j).r (g.run x) a)
    (tasks : J→LocalExperiment.{f,m} X F)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K j).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R)) :
    JointFixedOptimal F G (fun j=>(tasks j).Space) (fun j=>(tasks j).Q) (fun j=>(tasks j).S) := by
  let T := fun j↦endMenuPullExperiment g (tasks j)
  let U : J→Setoid Unit := fun _=>⟨fun _ _=>True,⟨fun _=>trivial,fun _=>trivial,fun _ _=>trivial⟩⟩
  let O : Observation (fun _ : J=>Unit) U G :=
    ⟨fun _ _=>(),fun _=>measurable_const,fun _ _ _ _=>trivial⟩
  have hf : JointFiberCarries (fun _ : J=>Unit) U G G :=
    fun _=>⟨⟨id,measurable_id,fun _ _=>Iff.rfl⟩,fun _ _ _=>trivial⟩
  have hc : FibreControls (fun _ : J=>Unit) U G O T := by
    intro j _
    obtain ⟨μ,hμ,h⟩ := control j a
    exact ⟨μ,hμ,fun x _=>h (g.run x) (hClass j x)⟩
  obtain ⟨e,q,hq,hopt⟩ := printed_joint_optimal_laws_sufficient
    (fun _ : J=>Unit) U G G O prime hf T hc
  let e' : BorelRelCopy G F :=
    ⟨g.run∘e.run,g.b.comp e.b,fun x y↦(g.rel (e.run x) (e.run y)).trans (e.rel x y)⟩
  exact ⟨e',q,hq,hopt⟩

#print axioms endMenuLiftedFS_prime
#print axioms endMenu_fixed_laws_on_given_joint_class

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

set_option maxHeartbeats 2000000 in
/-- The passing-cut arm at the original scope of local controlled
experiments. This proves a fixed exact optimum for each of the
countably many experiments, hence in particular the printed unit
score assertion. The choice of class and the law tuple are actual. -/
theorem endMenu_satisfied_ordinal_fixed_laws
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hfwd : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r)
    (hcut : ∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a)
    (K : J→Setoid X)
    (hK : Chapter1.AnalyticCoarsenings F.r (fun j => (K j).r))
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    {P : Type t} [Countable P] (observed : P→J)
    (tasks : P→LocalExperiment.{f,m} X F)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (observed j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R)) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (g : Diagram D→X) (p : ∀ j,Measure (tasks j).Space),
      Measurable g ∧ (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
        (∀ j,p j∈(tasks j).Q) ∧
        ∀ j x,p j (JointSection (tasks j).S (g x))=⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S (g x)) := by
  let M := instantiatedPrintedIntervalTheorem a hc
  let hcB := countableOrdinalDown hc hb
  let N := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec N.schedule
  have ha : 0<a := hb₀.trans_le hb
  obtain ⟨x,hx⟩ := actual_conditional_lower_of_canonization hc ha M F.r S T Q
    (actual_analytic_canonization_of_411 hc ha M) hfwd Set.univ (fun j=>(K j).r) hK hRule
  let A := Chapter1.pointClass (Chapter1.joint (fun j=>(K j).r) Set.univ) x
  have hR := (conditional_positive_target_arithmetic M.L hc (fsStrictBelow_of_countable hc M.L)
    S T Q hQ Set.univ b hb₀ hb).mpr hcut
  have hFS : Chapter1.Reduces (FS N.L b).rel (FS M.L b).rel := fsChangeLadders N.L M.L b hcB
  obtain ⟨r,mr,hr⟩ := hFS.trans (hR.trans hx)
  let Z := ULift.{f} (FS N.L b).carrier
  let ZR := endMenuLiftedFS.{u,f} N.L b
  let r₀ : BorelRelCopy ZR F := ⟨fun z : Z↦(r z.down).val,
    measurable_subtype_coe.comp (mr.comp measurable_down),fun x y↦(hr x.down y.down).symm⟩
  have hClass (j : J) (z : Z) : (K j).r (r₀.run z) x :=
    (K j).symm ((r z.down).property j (mem_univ _))
  obtain ⟨g,p,hp,hval⟩ := endMenu_fixed_laws_on_given_joint_class (endMenuLiftedFS_prime hcB hb₀ N)
    r₀ (fun j=>K (observed j)) x (fun j=>hClass (observed j)) tasks control
  obtain ⟨c,mc,hc₁⟩ := (N.initial b hb₀ le_rfl).2
  exact ⟨g.run∘ULift.up∘c,p,g.b.comp (measurable_up.comp mc),
    fun x y↦(hc₁ x y).trans (g.rel (ULift.up (c x)) (ULift.up (c y))).symm,
    hp,fun j x↦hval j (ULift.up (c x))⟩

#print axioms endMenu_satisfied_ordinal_fixed_laws

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

theorem endMenu_normalizedTV_self {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) : normalizedTV μ μ=0 := by
  unfold normalizedTV
  simp

/-- In the failure example no candidate cardinal smaller than the
continuum can support pointwise positive scores on any full copy,
even when the winning candidate may change with the parameter. -/
theorem endMenu_below_continuum_impossible
    {b : Ordinal.{u}} (hc : Countable (Iio b))
    {X : Type f} [MeasurableSpace X] (F : Setoid X)
    {J : Type v} (A : J→X→Set endMenuFairPair) (φ : endMenuActualDiagram hc→X)
    (hCopy : EndMenuFixedCopyTail.{u,v,f,m} hc F A φ)
    (ι : Type m) (hι : Cardinal.mk ι<Cardinal.continuum)
    (τ : J→ι→Measure endMenuFairPair) (ht : ∀ j i,IsFiniteMeasure (τ j i)) :
    ¬∀ j x,∃ i,0<τ j i (A j (φ x)) := by
  intro hPos
  obtain ⟨j,g,hg,_,htv,_⟩ := hCopy
  have dense' (μ : Measure endMenuFairPair) (hμ : μ∈range (τ j))
      (ε : ℝ≥0∞) (hε : 0<ε) : ∃ i, normalizedTV μ (τ j i)<ε := by
    obtain ⟨i,rfl⟩ := hμ
    exact ⟨i,by rwa [endMenu_normalizedTV_self]⟩
  obtain ⟨w,hw⟩ := htv ι (τ j) hι (ht j) (range (τ j)) dense'
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hc).schedule
  let p : Diagram D := fun r n↦distinctEntry (D.shape r) n
  obtain ⟨y,hy⟩ := (hg w).2.1 p
  obtain ⟨i,hi⟩ := hPos j y
  rw [hy,hw (τ j i) (mem_range_self i) p] at hi
  exact (lt_irrefl _ hi)

theorem endMenu_Haar_jointly_Borel
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    (K : Setoid X) (e : X→FairTape) (he : MeasurableEmbedding e)
    (mK : MeasurableSet {p : X×X | K.r p.1 p.2}) :
    MeasurableSet {p : X×endMenuFairPair | p.2∈endMenuHaarEvent K e p.1} := by
  let S := {p : X×X | K.r p.1 p.2}
  let Q (p : X×X) := (p.1,e p.2)
  have mQ : Measurable Q := measurable_fst.prodMk (he.measurable.comp measurable_snd)
  have iQ : Injective Q := by
    intro a b h
    exact Prod.ext (show a.1=b.1 from congrArg (Prod.fst : X×FairTape→X) h)
      (he.injective (congrArg (Prod.snd : X×FairTape→FairTape) h))
  have mB : MeasurableSet (Q '' S) := (mQ.measurableEmbedding iQ).measurableSet_image.2 mK
  let G (p : X×endMenuFairPair) := (p.1,xorDifference p.2)
  have mG : Measurable G := measurable_fst.prodMk (measurable_xorDifference.comp measurable_snd)
  convert mG mB using 1
  ext p
  constructor
  · intro hp
    obtain ⟨y,hy,e⟩ := hp
    exact ⟨(p.1,y),hy,Prod.ext rfl e⟩
  · intro hp
    obtain ⟨⟨x,y⟩,h,eq⟩ := hp
    have e : x=p.1 := congrArg Prod.fst eq
    exact ⟨y,e ▸ h,congrArg Prod.snd eq⟩

#print axioms endMenu_below_continuum_impossible
#print axioms endMenu_Haar_jointly_Borel

end
end InvariantsUniversality.Chapter18


open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal Cardinal


namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section

/-- Literal standard-Borel failure arm of Corollary end:menu, including
the minimum-menu conclusion and joint Borelness of the actual reward
bank. The small-menu quantifiers still range over all laws, not just
admissible couplings. -/
theorem printed_endMenu_failure
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel)
    (hfail : ¬∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (K : J→Setoid X) (e : X→FairTape),
      MeasurableEmbedding e ∧
      (∀ j, MeasurableSet {p : X×X | (K j).r p.1 p.2}) ∧
      (∀ j x y,F.r x y → (K j).r x y) ∧
      Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r) ∧
      (∀ j,MeasurableSet {p : X×endMenuFairPair | p.2∈endMenuHaarEvent (K j) e p.1}) ∧
      (∀ j x y,(K j).r x y → endMenuHaarLaw (e y) (endMenuHaarEvent (K j) e x)=1) ∧
      (∀ t,(endMenuHaarLaw t).fst=fair ℕ ∧ (endMenuHaarLaw t).snd=fair ℕ) ∧
      (∃ φ : Diagram D→X,Measurable φ ∧ (∀ x y,Prefix D b x y ↔ F.r (φ x) (φ y))) ∧
      ∀ (φ : Diagram D→X),Measurable φ →
        (∀ x y,Prefix D b x y ↔ F.r (φ x) (φ y)) →
        EndMenuFixedCopyTail.{u,v,f,m} hcB F (fun j=>endMenuHaarEvent (K j) e) φ ∧
        ∀ (ι : Type m),Cardinal.mk ι<Cardinal.continuum →
          ∀ τ : J→ι→Measure endMenuFairPair,(∀ j i,IsFiniteMeasure (τ j i)) →
            ¬∀ j x,∃ i,0<τ j i (endMenuHaarEvent (K j) e (φ x)) := by
  let := upgradeStandardBorel X
  let M := instantiatedPrintedIntervalTheorem a hc
  let hcB := countableOrdinalDown hc hb
  let N := instantiatedPrintedIntervalTheorem b hcB
  let D := printedDiagramSpec N.schedule
  obtain ⟨r,_,_⟩ := hE.1
  let _ : Nonempty X := ⟨r (FS M.L a).point⟩
  have fromD : Chapter1.Reduces (Prefix D b) (FS N.L b).rel := (N.initial b hb₀ le_rfl).2
  have toL : Chapter1.Reduces (FS N.L b).rel (FS M.L b).rel := fsChangeLadders N.L M.L b hcB
  have toA : Chapter1.Reduces (FS M.L b).rel (FS M.L a).rel := fsMono M.L a hc b hb
  have hExists := fromD.trans (toL.trans (toA.trans hE.1))
  obtain ⟨K,e,he,mK,hK,hRule,hOne,hLaw,hTail⟩ :=
    endMenu_failed_ordinal_Haar_every_copy hc hb₀ hb S T Q hQ F hE.2 hfail
  refine ⟨K,e,he,mK,hK,hRule,fun j=>endMenu_Haar_jointly_Borel (K j) e he (mK j),hOne,hLaw,hExists,?_⟩
  intro φ mφ hφ
  have ht := hTail φ mφ hφ
  exact ⟨ht,fun ι hι τ hτ=>endMenu_below_continuum_impossible _ F _ φ ht ι hι τ hτ⟩

/-- Literal standard-Borel passing arm of Corollary end:menu. The
given classwise controls retain exactly their 7.4.1 meaning, and
the unit-value hypothesis is pointwise on the actual parameter
space, not an almost-sure replacement. -/
theorem printed_endMenu_unit_value
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hfwd : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r)
    (hcut : ∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a)
    (K : J→Setoid X)
    (hKa : ∀ j,AnalyticBorelGraph (K j).r)
    (hKc : ∀ j x y,F.r x y → (K j).r x y)
    (hRule : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    {P : Type t} [Countable P] (observed : P→J)
    (tasks : P→LocalExperiment.{f,m} X F)
    (control : ∀ j y,∃ μ : Measure (tasks j).Space,IsFiniteMeasure μ ∧
      ∀ x,(K (observed j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R≪μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q,q.val R)=(⨆ q : C,q.val.val R))
    (one : ∀ j x, (⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S x))=1) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    ∃ (g : Diagram D→X) (p : ∀ j,Measure (tasks j).Space),
      Measurable g ∧ (∀ x y,Prefix D b x y ↔ F.r (g x) (g y)) ∧
      (∀ j,p j∈(tasks j).Q) ∧ ∀ j x,p j (JointSection (tasks j).S (g x))=1 := by
  let := upgradeStandardBorel X
  have hK : Chapter1.AnalyticCoarsenings F.r (fun j=>(K j).r) :=
    ⟨hKa,fun j=>(K j).iseqv,hKc⟩
  obtain ⟨g,p,mg,hg,hp,hval⟩ :=
    endMenu_satisfied_ordinal_fixed_laws hc hb₀ hb S T Q hQ F hfwd hcut K hK hRule observed tasks control
  exact ⟨g,p,mg,hg,hp,fun j x=>(hval j x).trans (one j (g x))⟩

#print axioms printed_endMenu_failure
#print axioms printed_endMenu_unit_value

end
end InvariantsUniversality.Chapter18
