import IUPrintedFinitePacketGrowthStock
import IUPrintedCorpusOrdinaryUpperShapesStock
import IUPrintedJointBottomPreparationsStock
universe u v w z s
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

/-- The literal jointly supported bottom code, lookup, and raw alphabet
enumerators, with no externally supplied coding bank. -/
theorem printedActualCorpus_joint_inputs (hc : Countable (Rank a))
    (single : PrintedSingleOpenFamily S) (pair : PrintedPairOpenFamily.{u,v} S) :
    let R : PrintedGoodPayloadRequests.{max (u+1) v,u+1} := single.payloadRequest hc
    ∃ (tag : Rank a↪ℕ) (_E : PrintedAlphabetEnumerators (printedDiagramSpec S))
        (Q : PrintedBottomWordCode) (A : List ℕ→Bool),
      (∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p) ∧
      R.Supports Q ∧ (pair.payloadRequest hc).Supports Q ∧
      (∀ i p k, PrintedTrialLegal p → ∃ n∈printedLookupCylinderPartition i, k≤n ∧
        ∀ t∈p, A (printedTrialEval n t.1)=t.2) ∧
      ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
        ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C) := by
  let _ : Countable (Rank a) := hc
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Rank a)
  let tag : Rank a↪ℕ := ⟨f,hf⟩
  obtain ⟨E⟩ := printedAlphabetEnumerators_exist (printedDiagramSpec S) hc
  obtain ⟨Q,A,hpool,hs,hp,hA,hT⟩ := printedActualCorpus_joint_preparations S hc tag single pair
  exact ⟨tag,E,Q,A,hpool,hs,hp,hA,hT⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_joint_inputs


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

abbrev PrintedRawSlot (a : Ordinal.{u}) := Rank a × ℕ

def printedRawSlotParent {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (p : PrintedRawSlot a) : Option (PrintedRawSlot a) :=
  ((scheduleNode S p.1).parent).map (fun q=>(q.rank.1,q.parent p.2))

theorem printedRawSlotParent_lt {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) {p q : PrintedRawSlot a} (h : printedRawSlotParent S p=some q) :
    q.1.1<p.1.1 := by
  unfold printedRawSlotParent at h
  cases e : (scheduleNode S p.1).parent with
  | none => simp [e] at h
  | some up =>
    have he : (up.rank.1,up.parent p.2)=q := by simpa only [e,Option.map_some,Option.some.injEq] using h
    rw [←he]
    exact up.rank.2

/-- A raw request at an address has its actual parent as a prerequisite.
A limit path can additionally require finitely many actual earlier rungs. -/
def printedRawSlotPrereqs {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (extra : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (p : PrintedRawSlot a) : Finset {q : PrintedRawSlot a // q.1.1<p.1.1} :=
  (extra p) ∪ ((printedRawSlotParent S p).pbind (fun q h=>some ⟨q,printedRawSlotParent_lt S (by cases e : printedRawSlotParent S p <;> simp_all)⟩)).toFinset

theorem printedRawSlotPrereqs_parent {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (extra : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (p q : PrintedRawSlot a) (h : printedRawSlotParent S p=some q) :
    ⟨q,printedRawSlotParent_lt S h⟩∈printedRawSlotPrereqs S extra p := by
  unfold printedRawSlotPrereqs
  apply Finset.mem_union_right
  simp [h]

def printedRawSlotClosure {a : Ordinal.{u}}
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (p : PrintedRawSlot a) : Finset (PrintedRawSlot a) :=
  insert p ((deps p).attach.biUnion (fun q=>printedRawSlotClosure deps q.1.1))
termination_by p.1.1
decreasing_by exact q.1.2

theorem printedRawSlotClosure_self {a : Ordinal.{u}}
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (p : PrintedRawSlot a) : p∈printedRawSlotClosure deps p := by
  rw [printedRawSlotClosure]; exact Finset.mem_insert_self _ _

theorem printedRawSlotClosure_closed {a : Ordinal.{u}}
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (p : PrintedRawSlot a) : ∀ z∈printedRawSlotClosure deps p, ∀ q∈deps z, q.1∈printedRawSlotClosure deps p := by
  have hw : WellFounded (fun p z : PrintedRawSlot a=>p.1.1<z.1.1) :=
    InvImage.wf (fun q : PrintedRawSlot a=>q.1.1) (wellFounded_lt (α:=Ordinal.{u}))
  induction p using hw.induction with
  | h p ih =>
    intro z hz q hq
    rw [printedRawSlotClosure] at hz ⊢
    rcases Finset.mem_insert.mp hz with e|e
    · subst z
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨q,hq⟩,Finset.mem_attach _ _,printedRawSlotClosure_self deps q.1⟩)
    · obtain ⟨t,ht,htz⟩ := Finset.mem_biUnion.mp e
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨t,ht,ih t.1.1 t.1.2 z htz q hq⟩)

def printedRawRequestsClosed {a : Ordinal.{u}}
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (s : Finset (PrintedRawSlot a)) : Finset (PrintedRawSlot a) :=
  s.biUnion (printedRawSlotClosure deps)

theorem printedRawRequestsClosed_contains {a : Ordinal.{u}}
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    {s : Finset (PrintedRawSlot a)} {p : PrintedRawSlot a} (h : p∈s) :
    p∈printedRawRequestsClosed deps s :=
  Finset.mem_biUnion.mpr ⟨p,h,printedRawSlotClosure_self deps p⟩

theorem printedRawRequestsClosed_closes {a : Ordinal.{u}}
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    {s : Finset (PrintedRawSlot a)} {p : PrintedRawSlot a} (h : p∈printedRawRequestsClosed deps s)
    {q} (hq : q∈deps p) : q.1∈printedRawRequestsClosed deps s := by
  obtain ⟨t,ht,hh⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨t,ht,printedRawSlotClosure_closed deps t p hh q hq⟩

theorem printedRawRequests_next {a : Ordinal.{u}}
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (D : Finset (PrintedRawSlot a))
    (hD : ∀ p∈D, ∀ q∈deps p, q.1∈D)
    (used : PrintedRawSlot a→Prop)
    (hNot : ¬∀ p∈D,used p) :
    ∃ p∈D, ¬used p ∧ ∀ q∈deps p,used q.1 := by
  let R := D.filter (fun p=>¬used p)
  have hR : R.Nonempty := by
    push_neg at hNot
    obtain ⟨p,hp,hu⟩ := hNot
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hu⟩⟩
  have hI : (R.image (fun p=>p.1.1)).Nonempty := hR.image _
  obtain ⟨p,hp,hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ hI)
  refine ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,?_⟩
  intro q hq
  by_contra hn
  have he : q.1∈R := Finset.mem_filter.mpr ⟨hD p (Finset.mem_filter.mp hp).1 q hq,hn⟩
  have hLe := Finset.min'_le _ q.1.1.1 (Finset.mem_image_of_mem (fun p : PrintedRawSlot a=>p.1.1) he)
  rw [←hmin] at hLe
  exact (not_le_of_gt q.2) hLe

def PrintedFiniteSingleGraph.insertPair {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (G : PrintedFiniteSingleGraph S) (r : Rank a) (i j : ℕ)
    (hi : ∀ j', ¬G.graph r i j') (hj : ∀ i', ¬G.graph r i' j)
    (hp : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      G.graph p.rank.1 (p.parent i) (p.parent j)) :
    PrintedFiniteSingleGraph S where
  graph q i' j' := G.graph q i' j' ∨ (q=r ∧ i'=i ∧ j'=j)
  finite q := by
    refine ((G.finite q).union (Set.finite_singleton (i,j))).subset ?_
    rintro ⟨i',j'⟩ (h | ⟨h,hi,hj⟩)
    · exact Or.inl h
    · exact Or.inr (Prod.ext hi hj)
  leftUnique q i' j' k hj' hk := by
    rcases hj' with h|h <;> rcases hk with h'|h'
    · exact G.leftUnique _ _ _ _ h h'
    · rcases h' with ⟨e,f,g⟩
      exact False.elim (hi j' (e ▸ f ▸ h))
    · rcases h with ⟨e,f,g⟩
      exact False.elim (hi k (e ▸ f ▸ h'))
    · exact h.2.2.trans h'.2.2.symm
  rightUnique q i' k j' hi' hk := by
    rcases hi' with h|h <;> rcases hk with h'|h'
    · exact G.rightUnique _ _ _ _ h h'
    · rcases h' with ⟨e,f,g⟩
      exact False.elim (hj i' (e ▸ g ▸ h))
    · rcases h with ⟨e,f,g⟩
      exact False.elim (hj k (e ▸ g ▸ h'))
    · exact h.2.1.trans h'.2.1.symm
  ancestor q i' j' h p hP := by
    rcases h with h|⟨rfl,rfl,rfl⟩
    · exact Or.inl (G.ancestor _ _ _ h p hP)
    · exact Or.inl (hp p hP)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRawRequestsClosed_closes
#print axioms InvariantsUniversality.Chapter4.Interval.printedRawRequests_next
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.insertPair

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedRawBase {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (z : Diagram (printedDiagramSpec S)) (r : Rank a) (h : r.1=0) (i : ℕ) : PrintedCantor :=
  occurrenceReadRaw printedRawReaderSpec S r (fun _=>z) (.base false r h i)

def printedRawBit {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (z : Diagram (printedDiagramSpec S)) (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ) : Bool :=
  occurrenceReadRaw printedRawReaderSpec S r (fun _=>z) (.bit false q r h i j)

def printedRawPath {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (z : Diagram (printedDiagramSpec S)) (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ) : ℕ→ℕ :=
  occurrenceReadRaw printedRawReaderSpec S r (fun _=>z) (.path false r h i)

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def PrintedFiniteSingleGraph.BitsAgree (G : PrintedFiniteSingleGraph S)
    (x y : Diagram (printedDiagramSpec S)) : Prop :=
  ∀ (q r : Rank a) (h : q.1+1=r.1) (i j k l : ℕ), G.graph r i j → G.graph q k l →
    printedRawBit S x q r h i k=printedRawBit S y q r h j l

def PrintedFiniteSingleGraph.freshSource (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (F : Finset ℕ) : Finset ℕ :=
  F ∪ (G.finite r).toFinset.image Prod.fst

theorem PrintedFiniteSingleGraph.freshSource_sound (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (F : Finset ℕ) {i : ℕ} (h : i∉G.freshSource r F) :
    i∉F ∧ ∀ j, ¬G.graph r i j := by
  constructor
  · exact fun hi=>h (Finset.mem_union_left _ hi)
  · intro j hj
    exact h (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),(G.finite r).mem_toFinset.mpr hj,rfl⟩))

def PrintedFiniteSingleGraph.slotPorts (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (f : ℕ→Bool) : List (ℕ×Bool) :=
  (G.finite r).toFinset.toList.map (fun p=>(p.1,f p.2))

theorem PrintedFiniteSingleGraph.slotPorts_witness (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (f : ℕ→Bool) {i j : ℕ} (h : G.graph r i j) : (i,f j)∈G.slotPorts r f := by
  unfold PrintedFiniteSingleGraph.slotPorts
  exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr ((G.finite r).mem_toFinset.mpr h),rfl⟩

theorem PrintedFiniteSingleGraph.slotPorts_nodup (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (f : ℕ→Bool) : ((G.slotPorts r f).map Prod.fst).Nodup := by
  unfold PrintedFiniteSingleGraph.slotPorts
  rw [List.map_map]
  apply List.Nodup.map_on _ (Finset.nodup_toList _)
  intro p hp q hq e
  have ev : p.1=q.1 := e
  have h₁ := (G.finite r).mem_toFinset.mp (Finset.mem_toList.mp hp)
  have h₂ := (G.finite r).mem_toFinset.mp (Finset.mem_toList.mp hq)
  have h₂' : G.graph r p.1 q.2 := ev.symm ▸ h₂
  exact Prod.ext ev (G.leftUnique _ _ _ _ h₁ h₂')

theorem PrintedFiniteSingleGraph.insertPair_bits (G : PrintedFiniteSingleGraph S)
    (x y : Diagram (printedDiagramSpec S)) (hG : G.BitsAgree x y)
    (r : Rank a) (i j : ℕ)
    (hi : ∀ k, ¬G.graph r i k) (hj : ∀ k, ¬G.graph r k j)
    (hp : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      G.graph p.rank.1 (p.parent i) (p.parent j))
    (hLow : ∀ (q : Rank a) (h : q.1+1=r.1) (l m : ℕ), G.graph q l m →
      printedRawBit S x q r h i l=printedRawBit S y q r h j m)
    (hHigh : ∀ (t : Rank a) (h : r.1+1=t.1) (l m : ℕ), G.graph t l m →
      printedRawBit S x r t h l i=printedRawBit S y r t h m j) :
    (G.insertPair r i j hi hj hp).BitsAgree x y := by
  intro q t h l m k n h₁ h₂
  rcases h₁ with h₁|⟨e₁,e₂,e₃⟩ <;> rcases h₂ with h₂|⟨e₄,e₅,e₆⟩
  · exact hG _ _ _ _ _ _ _ h₁ h₂
  · subst q
    subst k
    subst n
    exact hHigh _ _ _ _ h₁
  · subst t
    subst l
    subst m
    exact hLow _ _ _ _ h₂
  · have hEq : q=t := e₄.trans e₁.symm
    exact False.elim ((ne_of_gt (lt_add_one q.1)) (h.trans (congrArg Subtype.val hEq).symm))

theorem PrintedFiniteSingleGraph.limit_old_prefix 
    (G : PrintedFiniteSingleGraph S) (y : Diagram (printedDiagramSpec S))
    (r : Rank a) (hr : IsSuccLimit r.1) (j N : ℕ)
    (hCovered : ∀ n<N, ∃ i, G.graph (scheduleLadder L r hr n).1 i
          (prefixRead n (S.words r n) (printedRawPath S y r hr j))) :
    ∃ old : List ℕ, old.length=N ∧
      ∀ (u : ℕ→ℕ), (∀ (n : ℕ) (hn : n<old.length),u n=old[n]'hn) →
        ∀ n<N, G.graph (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) u)
          (prefixRead n (S.words r n) (printedRawPath S y r hr j)) := by
  let F := G.complete.inverse
  let w := F.paths r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)
    (printedRawPath S y r hr j)
  let old := List.ofFn (fun n : Fin N=>w n.1)
  refine ⟨old,List.length_ofFn,?_⟩
  intro u hu n hn
  have eq : prefixRead n (S.words r n) u=prefixRead n (S.words r n) w := by
    unfold prefixRead
    congr 1
    funext k
    have hk : k.1<old.length := by
      rw [List.length_ofFn]
      exact (Nat.lt_succ_iff.mp k.2).trans_lt hn
    rw [hu k.1 hk]
    exact List.getElem_ofFn ..
  rw [eq,F.path r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)]
  obtain ⟨i,hI⟩ := hCovered n hn
  have hEq := G.complete_matches _ _ _ hI
  change G.graph _ ((G.complete.perm _).symm _) _
  rw [←hEq,Equiv.symm_apply_apply,hEq]
  exact hI

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.limit_old_prefix
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.insertPair_bits


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000 in
theorem printedOrdinaryTrial_prepare_lower_ports {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (s r : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ)
    (low : List ℕ) (hLow : low.Nodup) :
    let D := printedDiagramSpec S
    let P := printedCatalogueParentData S hc E r p x parent
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j) ∧
      (low.map (fun i =>
        let A := renderedPrintedOutput S hc E x s i
        (A.label,(printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W.map (E.read r),[]) A.word).2))).Nodup := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let lower := fun i=>renderedPrintedOutput S hc E x s i
  let probe : List (PrintedAlphabetName D r) := low.flatMap (fun i=>(lower i).word.map (fun e=>PrintedAlphabetName.marker mark e))
  let exactWord := probe++[]
  let W := printedCanonicalTestNumbers D L hc E x exactWord
  let W' := W.map (E.read r)
  obtain ⟨hW,hNames⟩ := printedCanonicalTestNumbers_spec D L hc E x exactWord
  change List.Forall₂ (AlphabetNameEq D x x) exactWord W' at hNames
  refine ⟨W,hW,?_⟩
  · refine List.Nodup.map_on ?_ hLow
    intro i hi j hj hEq
    have hLabel : (lower i).label=(lower j).label := congrArg Prod.fst hEq
    have hEq' :
        (printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) (lower i).word).2 =
        (printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) (lower j).word).2 :=
      by simpa only using (Prod.mk.inj hEq).2
    have hProf : printedSuccessorWordProfile D r s hs hlt p h x W' (lower i).word =
        printedSuccessorWordProfile D r s hs hlt p h x W' (lower j).word :=
      congrArg (fun q => q.2.2.1) hEq'
    have moved (i : ℕ) :
        printedSuccessorWordProfile D r s hs hlt p h x exactWord (lower i).word =
          printedSuccessorWordProfile D r s hs hlt p h x W' (lower i).word :=
      printedSuccessorWordProfile_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl x)
        hNames (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
    have marks (e : PrintedAlphabetName D s) (he : e∈(lower i).word++(lower j).word) :
        (.marker mark e : PrintedAlphabetName D r)∈exactWord := by
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      rcases List.mem_append.mp he with he|he
      · exact ⟨i,hi,List.mem_map.mpr ⟨e,he,rfl⟩⟩
      · exact ⟨j,hj,List.mem_map.mpr ⟨e,he,rfl⟩⟩
    have hjoint := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x exactWord
      (lower i).word (lower j).word mark marks ((moved i).trans (hProf.trans (moved j).symm))
    exact printedRenderedOutput_identifies_slot S hc E s x i j hLabel hjoint

set_option maxHeartbeats 1500000 in
/-- A terminal ordinary successor uses one lookup experiment for its incoming bits. -/
theorem printedActualCorpus_terminal_successor_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent part : ℕ) (W : List ℕ)
    (hW : ∀ j∈W, firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x j=j)
    (lower : List (ℕ×Bool)) (F : Finset ℕ)
    (hKey : let D := printedDiagramSpec S
      let P := printedCatalogueParentData S hc E r p x parent
      ((lower.map (fun q=>
        let u := renderedPrintedOutput S hc E x s q.1
        (u.label,(printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W.map (E.read r),[]) u.word).2))).Nodup)) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, printedHasParent (D:=D) p parent i ∧
      (∃ m∈parts part, printedNumberedBodyAt S hc E r s x i=(m,W,[])) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let P := printedCatalogueParentData S hc E r p x parent
  let W' := W.map (E.read r)
  let low := fun q : ℕ×Bool =>
    let u := renderedPrintedOutput S hc E x s q.1
    ((u.label,printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) u.word),q.2)
  let bank := (lower.map low).map (fun q=>(printedLookupVariableRestriction tag r q.1.1 q.1.2,q.2))
  have hL : PrintedTrialLegal bank := by
    constructor
    · intro q hq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
      exact ⟨0,by simp [printedLookupVariableRestriction]⟩
    · refine ⟨0,fun n _=>?_⟩
      have hi : Injective (fun q : List ℕ × (List ℕ × PrintedLetterVector × PrintedLetterVector ×
          List (List ℕ × ℕ × PrintedLetterVector)) => printedLookupKey tag r q.1 (n,q.2)) := by
        intro u v he
        have h : (r,u.1,(n,u.2))=(r,v.1,(n,v.2)) := printedLookupKey_injective tag he
        exact Prod.ext (congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.1) h)
          (congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.2.2) h)
      have hN := hKey.map hi
      simpa only [bank,low,List.map_map,Function.comp_def,printedLookupVariableRestriction_eval] using hN
  let used := F.image (fun i=>(printedNumberedBodyAt S hc E r s x i).1)
  let k := used.sup id+1
  obtain ⟨m,hm,hk,hScore⟩ := hA part bank k hL
  have hBody : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (m,W,[]) := by
    exact ⟨List.nodup_nil,by simp [numberedLowerNames],by simpa [numberedUpperNames] using hW⟩
  obtain ⟨i,hi,hI⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent _ hBody
  obtain ⟨hB,hLabel,hWord⟩ := printedCatalogueSuccessor_body_render S hc E r s hs hlt p h
    x parent i m W hi hI
  have hFresh : i∉F := by
    intro he
    have hFirst : (printedNumberedBodyAt S hc E r s x i).1 = m := congrArg Prod.fst hI
    have hh : m∈used := by
      rw [←hFirst]
      exact Finset.mem_image_of_mem _ he
    have hle : m≤used.sup id := Finset.le_sup (f:=id) hh
    exact (not_le_of_gt (Nat.lt_add_one _)) (hk.trans hle)
  refine ⟨i,hFresh,hi,⟨m,hm,hI⟩,?_⟩
  · intro q hq
    let z := low q
    have hMem : (printedLookupVariableRestriction tag r z.1.1 z.1.2,z.2)∈bank :=
      List.mem_map_of_mem (List.mem_map_of_mem hq)
    have hScore' := hScore _ hMem
    rw [printedLookupVariableRestriction_eval] at hScore'
    change (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i q.1]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hB]
    exact hScore'

theorem printedActualCorpus_terminal_successor_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent part : ℕ)
    (lower : List (ℕ×Bool)) (F : Finset ℕ)
    (hLower : (lower.map Prod.fst).Nodup) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, printedHasParent (D:=D) p parent i ∧
      (∃ (m : ℕ) (W : List ℕ), m∈parts part ∧ printedNumberedBodyAt S hc E r s x i=(m,W,[])) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) := by
  obtain ⟨W,hW,hLow⟩ := printedOrdinaryTrial_prepare_lower_ports S hc E s r hs hlt p h
    x parent (lower.map Prod.fst) hLower
  obtain ⟨i,hi,hpar,⟨m,hm,hbody⟩,hlo⟩ := printedActualCorpus_terminal_successor_trial S hc tag E Q parts A hA r s hs hlt p h
    x parent part W hW lower F (by simpa only [List.map_map,Function.comp_def] using hLow)
  exact ⟨i,hi,hpar,⟨m,W,hm,hbody⟩,hlo⟩

set_option maxHeartbeats 1700000 in
/-- A terminal limit has no outgoing bit demands, but retains its actual arbitrary old initial path. -/
theorem printedActualCorpus_terminal_limit_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (old : List ℕ) (F : Finset ℕ) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ m∈parts part,
      printedWordBodyRoster D L hc (E.read r) (List ℕ) x i=(old,m,[])) ∧
      (∀ n (hn : n<old.length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C r i) : ℕ→ℕ) n=old[n]'hn) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let W : List ℕ := []
  let used := F.image (fun i=>(f i).2.1)
  obtain ⟨m,hm,hk,hScore⟩ := hA part [] (used.sup id+1) (by simp [PrintedTrialLegal])
  have hBody : (old,m,W)∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2]
    simp [W,LegalNumberedWordBody]
  obtain ⟨i,hI⟩ := hBody
  have hFresh : i∉F := by
    intro he
    have hx : (f i).2.1∈used := Finset.mem_image_of_mem _ he
    have hh : m∈used := by rwa [hI] at hx
    exact (not_le_of_gt (Nat.lt_add_one _)) (hk.trans (Finset.le_sup (f:=id) hh))
  refine ⟨i,hFresh,⟨m,hm,hI⟩,?_⟩
  · intro n hn
    change (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C r i) : ℕ→ℕ) n=old[n]'hn
    rw [printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr x i]
    have hz : ∀ hn : n<(f i).1.length,
        printedDirectCorpusLimitPath S hc tag E r hr x i n=(f i).1[n]'hn :=
      fun hnt=>printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr x i n hnt
    rw [hI] at hz
    exact hz hn

set_option maxHeartbeats 1600000 in
/-- Terminal bottom donation in the chosen pool, avoiding all reserved empty words. -/
theorem printedActualCorpus_terminal_bottom_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : r.1=0)
    (hb : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (O : Set PrintedCantor)
    (hO : ∀ m∈parts part, ∀ n z, Q.encode m n z∈O) (F : Finset ℕ) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ (m : ℕ) (W : List ℕ), m∈parts part ∧ printedWordBodyRoster D L hc (E.read r) Unit x i=((),m,W)) ∧
      Eq.mp (congrArg Shape.Entry hb) (C r i) ∈ O ∧
      ((printedWordBodyRoster D L hc (E.read r) Unit x i).2.2≠[]) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let f := printedWordBodyRoster D L hc (E.read r) Unit x
  let W := printedCanonicalTestNumbers D L hc E x ([.dummy r] : List (PrintedAlphabetName D r))
  obtain ⟨hW,hSem⟩ := printedCanonicalTestNumbers_spec D L hc E x ([.dummy r] : List (PrintedAlphabetName D r))
  have hnonempty : W≠[] := by
    intro he
    have hh := hSem.length_eq
    change 1=(W.map (E.read r)).length at hh
    simp [he] at hh
  let used := F.image (fun i=>(f i).2.1)
  obtain ⟨m,hm,hk,hScore⟩ := hA part [] (used.sup id+1) (by simp [PrintedTrialLegal])
  have hBody : (((),m,W) : NumberedWordBody Unit)∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
    exact hW
  obtain ⟨i,hI⟩ := hBody
  have hFresh : i∉F := by
    intro he
    have hx : (f i).2.1∈used := Finset.mem_image_of_mem _ he
    have hh : m∈used := by rwa [hI] at hx
    exact (not_le_of_gt (Nat.lt_add_one _)) (hk.trans (Finset.le_sup (f:=id) hh))
  refine ⟨i,hFresh,⟨m,W,hm,hI⟩,?_,?_⟩
  · change Eq.mp (congrArg Shape.Entry hb) (C r i) ∈ O
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb x i]
    change printedBottomBodyReal S E Q r hr hb x (f i) ∈ O
    rw [hI]
    exact hO m hm _ _
  · change (f i).2.2≠[]
    rwa [hI]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_terminal_successor_donor
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_terminal_limit_donor
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_terminal_bottom_donor



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Actual all-shape ordinary donor on the fixed printed corpus: solve
every incidence against the finite graph, not merely selected probes.
Terminal ranks use a lower-only experiment and do not pad the ordinal. -/
theorem printedActualCorpus_ordinary_donor_all_shapes {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (x y : Diagram (printedDiagramSpec S)) (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (j parent part : ℕ) (O : Set PrintedCantor) (old : List ℕ) (F : Finset ℕ)
    (hO : ∀ m∈parts part, ∀ n z, Q.encode m n z∈O) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉G.freshSource r F,
      printedHasParent (D:=D) (scheduleNode S r).parent parent i ∧
      (∀ (hr : r.1=0), printedRawBase S C r hr i∈O ∧
        (printedWordBodyRoster D L hc (E.read r) Unit x i).2.2 ≠ []) ∧
      (∀ (hr : IsSuccLimit r.1) (n : ℕ) (hn : n<old.length), printedRawPath S C r hr i n=old[n]'hn) ∧
      (∀ (q : Rank a) (h : q.1+1=r.1) (l m : ℕ), G.graph q l m →
        printedRawBit S C q r h i l=printedRawBit S y q r h j m) ∧
      (∀ (t : Rank a) (h : r.1+1=t.1) (l m : ℕ), G.graph t l m →
        printedRawBit S C r t h l i=printedRawBit S y r t h m j) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let U := G.freshSource r F
  have upper : ∀ (t : Rank a) (h : r.1+1=t.1), ∃
      (htl : r.1<t.1) (p' : Option (ParentSpec t)) (ht : D.shape t=.successor ⟨r,htl⟩ h p'),
      let bank := G.slotPorts t (fun m=>printedRawBit S y r t h m j)
      (bank.map Prod.fst).Nodup ∧
      (∀ i, (∀ q∈bank,(Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) →
        ∀ (s : Rank a) (hs : r.1+1=s.1) (l m : ℕ), G.graph s l m →
          printedRawBit S C r s hs l i=printedRawBit S y r s hs m j) := by
    intro t h
    obtain ⟨p',htl,ht⟩ := shape_at_successor h (D.shape t)
    refine ⟨htl,p',ht,G.slotPorts_nodup _ _,?_⟩
    intro i hPort s hs l m hLM
    have eq : t=s := Subtype.ext (h.symm.trans hs)
    subst s
    have hX := hPort _ (G.slotPorts_witness _ _ hLM)
    exact (occurrenceReadRaw_bit printedRawReaderSpec S t (fun _=>C) false t ⟨r,htl⟩ h l i p' ht).trans hX
  have parent_eq : ∀ p : Option (ParentSpec r), parentSpec (D.shape r)=p →
      (scheduleNode S r).parent=p :=
    fun p h=>(printedDiagramAddressData S).nodeParent r ▸ h
  have lowVoid : ∀ i, (∀ q : Rank a, q.1+1≠r.1) →
      ∀ (q : Rank a) (h : q.1+1=r.1) (l m : ℕ), G.graph q l m →
        printedRawBit S C q r h i l=printedRawBit S y q r h j m :=
    fun i hn q h _ _ _ => False.elim (hn q h)
  have highVoid : ∀ i, (¬∃ t : Rank a, r.1+1=t.1) →
      ∀ (t : Rank a) (h : r.1+1=t.1) (l m : ℕ), G.graph t l m →
        printedRawBit S C r t h l i=printedRawBit S y r t h m j :=
    fun i hn t h _ _ _ => False.elim (hn ⟨t,h⟩)
  cases hSh : D.shape r with
  | base hr =>
    have hp : (scheduleNode S r).parent=none := parent_eq _ (by rw [hSh]; rfl)
    have hLow : ∀ q : Rank a, q.1+1≠r.1 :=
      fun q h=> not_lt_zero ((lt_add_one q.1).trans_eq (h.trans hr))
    have hLim : ¬IsSuccLimit r.1 := fun h=>h.ne_zero hr
    by_cases hNext : ∃ t : Rank a, r.1+1=t.1
    · obtain ⟨t,h⟩ := hNext
      obtain ⟨htl,p',ht,hn,hUp⟩ := upper t h
      obtain ⟨i,hi,_,hB,hN,hU⟩ := printedActualCorpus_ordinary_bottom_donor
        S hc tag E Q parts A hA r hr hSh t h htl p' ht x part O hO
        (G.slotPorts t (fun m=>printedRawBit S y r t h m j)) U hn
      exact ⟨i,hi,by rw [hp]; trivial,fun _=>⟨hB,hN⟩,fun hl=>False.elim (hLim hl),lowVoid i hLow,hUp i hU⟩
    · obtain ⟨i,hi,_,hB,hN⟩ := printedActualCorpus_terminal_bottom_donor
        S hc tag E Q parts A hA r hr hSh x part O hO U
      exact ⟨i,hi,by rw [hp]; trivial,fun _=>⟨hB,hN⟩,fun hl=>False.elim (hLim hl),lowVoid i hLow,highVoid i hNext⟩
  | successor s hs p =>
    have hp : (scheduleNode S r).parent=p := parent_eq _ (by rw [hSh]; rfl)
    have hBase : r.1≠0 := fun e=>not_lt_zero (s.2.trans_eq e)
    have hLim : ¬IsSuccLimit r.1 :=
      fun h=>h.succ_ne s.1.1 (by simpa only [Order.succ_eq_add_one] using hs)
    let lo := G.slotPorts s.1 (fun m=>printedRawBit S y s.1 r hs j m)
    have hLoN : (lo.map Prod.fst).Nodup := G.slotPorts_nodup _ _
    have hLo : ∀ i, (∀ q∈lo,(Eq.mp (congrArg Shape.Entry hSh) (C r i) : ℕ→Bool) q.1=q.2) →
        ∀ (q : Rank a) (h : q.1+1=r.1) (l m : ℕ), G.graph q l m →
          printedRawBit S C q r h i l=printedRawBit S y q r h j m := by
      intro i hPort q h l m hLM
      have eq : q=s.1 := occurrencePredUnique h hs
      subst q
      have hX := hPort _ (G.slotPorts_witness _ _ hLM)
      exact (occurrenceReadRaw_bit printedRawReaderSpec S r (fun _=>C) false r s hs i l p hSh).trans hX
    by_cases hNext : ∃ t : Rank a, r.1+1=t.1
    · obtain ⟨t,h⟩ := hNext
      obtain ⟨htl,p',ht,hn,hUp⟩ := upper t h
      obtain ⟨i,hi,hP,_,hL,hU⟩ := printedActualCorpus_ordinary_successor_donor
        S hc tag E Q parts A hA r s.1 t hs s.2 p hSh h htl p' ht x parent part lo
        (G.slotPorts t (fun m=>printedRawBit S y r t h m j)) U hLoN hn
      exact ⟨i,hi,hp.symm ▸ hP,fun hr=>False.elim (hBase hr),fun hl=>False.elim (hLim hl),hLo i hL,hUp i hU⟩
    · obtain ⟨i,hi,hP,_,hL⟩ := printedActualCorpus_terminal_successor_donor
        S hc tag E Q parts A hA r s.1 hs s.2 p hSh x parent part lo U hLoN
      exact ⟨i,hi,hp.symm ▸ hP,fun hr=>False.elim (hBase hr),fun hl=>False.elim (hLim hl),hLo i hL,highVoid i hNext⟩
  | limit hr ladder code =>
    have hp : (scheduleNode S r).parent=none := parent_eq _ (by rw [hSh]; rfl)
    have hLow : ∀ q : Rank a, q.1+1≠r.1 :=
      fun q h=>hr.succ_ne q.1 (by simpa only [Order.succ_eq_add_one] using h)
    by_cases hNext : ∃ t : Rank a, r.1+1=t.1
    · obtain ⟨t,h⟩ := hNext
      obtain ⟨htl,p',ht,hn,hUp⟩ := upper t h
      obtain ⟨i,hi,_,hL,hU⟩ := printedActualCorpus_ordinary_limit_donor
        S hc tag E Q parts A hA r hr t h htl p' ht x part old
        (G.slotPorts t (fun m=>printedRawBit S y r t h m j)) U hn
      exact ⟨i,hi,by rw [hp]; trivial,fun e=>False.elim (hr.ne_zero e),fun _=>hL,lowVoid i hLow,hUp i hU⟩
    · obtain ⟨i,hi,_,hL⟩ := printedActualCorpus_terminal_limit_donor
        S hc tag E Q parts A hA r hr x part old U
      exact ⟨i,hi,by rw [hp]; trivial,fun e=>False.elim (hr.ne_zero e),fun _=>hL,lowVoid i hLow,highVoid i hNext⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_donor_all_shapes

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}


def PrintedFiniteSingleGraph.GlobalFinite (G : PrintedFiniteSingleGraph S) : Prop :=
  {p : Rank a×ℕ×ℕ | G.graph p.1 p.2.1 p.2.2}.Finite

theorem PrintedFiniteSingleGraph.insertPair_globalFinite (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (i j : ℕ)
    (hi : ∀ k, ¬G.graph r i k) (hj : ∀ k, ¬G.graph r k j)
    (hp : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      G.graph p.rank.1 (p.parent i) (p.parent j)) (h : G.GlobalFinite) :
    (G.insertPair r i j hi hj hp).GlobalFinite := by
  refine (h.union (Set.finite_singleton (r,i,j))).subset ?_
  rintro ⟨t,k,m⟩ (h|⟨e₁,e₂,e₃⟩)
  · exact Or.inl h
  · exact Or.inr (Prod.ext e₁ (Prod.ext e₂ e₃))

def PrintedFiniteSingleGraph.Covers (G : PrintedFiniteSingleGraph S) (p : PrintedRawSlot a) : Prop :=
  ∃ i, G.graph p.1 i p.2

def PrintedFiniteSingleGraph.Contains (H G : PrintedFiniteSingleGraph S) : Prop :=
  ∀ r i j, G.graph r i j→H.graph r i j

theorem PrintedFiniteSingleGraph.Contains.trans {G H I : PrintedFiniteSingleGraph S}
    (h₁ : H.Contains G) (h₂ : I.Contains H) : I.Contains G :=
  fun r i j hg=>h₂ r i j (h₁ r i j hg)

theorem PrintedFiniteSingleGraph.Contains.covers {G H : PrintedFiniteSingleGraph S}
    (h : H.Contains G) {p : PrintedRawSlot a} (c : G.Covers p) : H.Covers p :=
  ⟨c.choose,h _ _ _ c.choose_spec⟩

def printedRequiredRungs (S : PrintedSchedule L a)
    (y : Diagram (printedDiagramSpec S)) (depth : PrintedRawSlot a→ℕ)
    (p : PrintedRawSlot a) : Finset {q : PrintedRawSlot a // q.1.1<p.1.1} :=
  if hr : IsSuccLimit p.1.1 then
    (Finset.univ : Finset (Fin (depth p))).image (fun n : Fin (depth p) =>
      ⟨((scheduleLadder L p.1 hr n).1,prefixRead n (S.words p.1 n) (printedRawPath S y p.1 hr p.2)),
        (scheduleLadder L p.1 hr n).2⟩)
  else ∅

def printedDataPrereqs (S : PrintedSchedule L a)
    (y : Diagram (printedDiagramSpec S)) (depth : PrintedRawSlot a→ℕ)
    (p : PrintedRawSlot a) : Finset {q : PrintedRawSlot a // q.1.1<p.1.1} :=
  printedRawSlotPrereqs S (printedRequiredRungs S y depth) p

theorem printedDataPrereqs_rung (S : PrintedSchedule L a)
    (y : Diagram (printedDiagramSpec S)) (depth : PrintedRawSlot a→ℕ)
    (p : PrintedRawSlot a) (hr : IsSuccLimit p.1.1) (n : ℕ) (hn : n<depth p) :
    ⟨((scheduleLadder L p.1 hr n).1,prefixRead n (S.words p.1 n) (printedRawPath S y p.1 hr p.2)),
      (scheduleLadder L p.1 hr n).2⟩ ∈ printedDataPrereqs S y depth p := by
  unfold printedDataPrereqs printedRawSlotPrereqs printedRequiredRungs
  rw [dif_pos hr]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨n,hn⟩,Finset.mem_univ _,rfl⟩)

def PrintedFiniteSingleGraph.BaseAgree (G : PrintedFiniteSingleGraph S)
    (x : Diagram (printedDiagramSpec S)) (O : PrintedRawSlot a→Set PrintedCantor) : Prop :=
  ∀ r i j, G.graph r i j → ∀ hr : r.1=0, printedRawBase S x r hr i∈O (r,j)

def PrintedFiniteSingleGraph.PathsAgree (G : PrintedFiniteSingleGraph S)
    (x y : Diagram (printedDiagramSpec S)) (depth : PrintedRawSlot a→ℕ) : Prop :=
  ∀ r i j, G.graph r i j → ∀ (hr : IsSuccLimit r.1) (n : ℕ), n<depth (r,j) →
    G.graph (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) (printedRawPath S x r hr i))
      (prefixRead n (S.words r n) (printedRawPath S y r hr j))

def PrintedFiniteSingleGraph.ReadsAgree (G : PrintedFiniteSingleGraph S)
    (x y : Diagram (printedDiagramSpec S)) (O : PrintedRawSlot a→Set PrintedCantor)
    (depth : PrintedRawSlot a→ℕ) : Prop :=
  G.BaseAgree x O ∧ G.BitsAgree x y ∧ G.PathsAgree x y depth

def printedMatchedParent (G : PrintedFiniteSingleGraph S) (r : Rank a) (j : ℕ) : ℕ :=
  match (scheduleNode S r).parent with
  | none => 0
  | some p => (G.complete.perm p.rank.1).symm (p.parent j)

theorem printedMatchedParent_correct (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (j : ℕ) (p : ParentSpec r) (hP : (scheduleNode S r).parent=some p)
    (hC : G.Covers (p.rank.1,p.parent j)) :
    G.graph p.rank.1 (printedMatchedParent G r j) (p.parent j) := by
  obtain ⟨u,hu⟩ := hC
  unfold printedMatchedParent
  rw [hP]
  have hF : G.complete.perm p.rank.1 u=p.parent j := G.complete_matches _ _ _ hu
  change G.graph _ ((G.complete.perm p.rank.1).symm (p.parent j)) (p.parent j)
  rw [←hF,Equiv.symm_apply_apply,hF]
  exact hu

end

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
variable (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ O, IsOpen O → O.Nonempty →
      ∃ part, ∀ m∈parts part, ∀ n z, Q.encode m n z∈O)
    (x y : Diagram (printedDiagramSpec S)) (O : PrintedRawSlot a→Set PrintedCantor)
    (depth : PrintedRawSlot a→ℕ)

local notation "Corpus" => printedConcreteMasterCorpus S hc tag E Q
  (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
local notation "Deps" => printedDataPrereqs S y depth

include hA hPool in
set_option maxHeartbeats 1600000 in
theorem printedActualCorpus_ordinary_ready_step
    (G : PrintedFiniteSingleGraph S) (hG : (G.ReadsAgree Corpus y O depth))
    (hO : ∀ p, IsOpen (O p) ∧ (O p).Nonempty)
    (p : PrintedRawSlot a)
    (hReady : ∀ q∈Deps p, G.Covers q.1)
    (hFresh : ¬G.Covers p) :
    ∃ H : PrintedFiniteSingleGraph S, H.Contains G ∧ (H.ReadsAgree Corpus y O depth) ∧ H.Covers p ∧ (G.GlobalFinite→H.GlobalFinite) ∧
      (∀ r i j, H.graph r i j → G.graph r i j ∨ (∀ hr : r.1=0,(printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2 ≠ [])) := by
  rcases p with ⟨r,j⟩
  let parent := printedMatchedParent G r j
  obtain ⟨part,hPart⟩ := hPool (O (r,j)) (hO (r,j)).1 (hO (r,j)).2
  have hRung (hr : IsSuccLimit r.1) : ∃ old : List ℕ, old.length=depth (r,j) ∧
      ∀ (u : ℕ→ℕ), (∀ (n : ℕ) (hn : n<old.length),u n=old[n]'hn) →
        ∀ n<depth (r,j), G.graph (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) u)
          (prefixRead n (S.words r n) (printedRawPath S y r hr j)) := by
    refine G.limit_old_prefix y r hr j _ ?_
    exact fun n hn=>hReady _ (printedDataPrereqs_rung S y depth (r,j) hr n hn)
  let old := if h : IsSuccLimit r.1 then (hRung h).choose else []
  obtain ⟨i,hi,hPar,hBase,hPath,hLo,hUp⟩ := printedActualCorpus_ordinary_donor_all_shapes
    S hc tag E Q parts A hA x y G r j parent part (O (r,j)) old ∅ hPart
  have hs : ∀ m, ¬G.graph r i m := (G.freshSource_sound r ∅ hi).2
  have ht : ∀ k, ¬G.graph r k j := fun k hk=>hFresh ⟨k,hk⟩
  have hp (p : ParentSpec r) (hP : (scheduleNode S r).parent=some p) :
      G.graph p.rank.1 (p.parent i) (p.parent j) := by
    have hh : printedRawSlotParent S (r,j)=some (p.rank.1,p.parent j) := by
      simp [printedRawSlotParent,hP]
    have hC : G.Covers (p.rank.1,p.parent j) :=
      hReady _ (printedRawSlotPrereqs_parent S (printedRequiredRungs S y depth) _ _ hh)
    have he : p.parent i=parent := by
      rw [hP] at hPar
      exact hPar
    rw [he]
    exact printedMatchedParent_correct G r j p hP hC
  let H := G.insertPair r i j hs ht hp
  refine ⟨H,fun _ _ _ h=>Or.inl h,⟨?_,G.insertPair_bits Corpus y hG.2.1 r i j hs ht hp hLo hUp,?_⟩,
    ⟨i,Or.inr ⟨rfl,rfl,rfl⟩⟩,G.insertPair_globalFinite r i j hs ht hp,?_⟩
  · intro t k m h hr
    rcases h with h|⟨e₁,e₂,e₃⟩
    · exact hG.1 t k m h hr
    · subst t
      subst k
      subst m
      exact (hBase hr).1
  · intro t k m h hr n hn
    rcases h with h|⟨e₁,e₂,e₃⟩
    · exact Or.inl (hG.2.2 t k m h hr n hn)
    · subst t
      subst k
      subst m
      apply Or.inl
      have hh : old=(hRung hr).choose := dif_pos hr
      have hE := (hRung hr).choose_spec.2
      rw [←hh] at hE
      exact hE _ (hPath hr) n hn
  · intro t k m h
    rcases h with h|⟨e₁,e₂,e₃⟩
    · exact Or.inl h
    · subst t
      subst k
      exact Or.inr (fun hr=>(hBase hr).2)

include hA hPool in
set_option maxHeartbeats 2400000 in
/-- Accomplish any finite set of genuine target requests together with all
ancestor and finite path prerequisites. Starting from a read-consistent
certificate, this adds only nonreserved ordinary records. -/
theorem printedActualCorpus_ordinary_finite_targets
    (requested : Finset (PrintedRawSlot a))
    (hO : ∀ p, IsOpen (O p) ∧ (O p).Nonempty)
    (G : PrintedFiniteSingleGraph S) (hG : (G.ReadsAgree Corpus y O depth)) :
    ∃ H : PrintedFiniteSingleGraph S, H.Contains G ∧ (H.ReadsAgree Corpus y O depth) ∧
      (∀ p∈printedRawRequestsClosed Deps requested,H.Covers p) ∧ (G.GlobalFinite→H.GlobalFinite) ∧
      (∀ r i j,H.graph r i j → G.graph r i j ∨ (∀ hr : r.1=0,(printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2 ≠ [])) := by
  let D := printedRawRequestsClosed Deps requested
  let missing (G : PrintedFiniteSingleGraph S) := D.filter (fun p=>¬G.Covers p)
  have hDone := fun (p : PrintedRawSlot a) (hp : p∈D)
    (q : {q : PrintedRawSlot a // q.1.1<p.1.1}) (hq : q∈Deps p)=>
      printedRawRequestsClosed_closes Deps hp hq
  have build (n : ℕ) : ∀ G : PrintedFiniteSingleGraph S, (missing G).card=n → (G.ReadsAgree Corpus y O depth) →
      ∃ H : PrintedFiniteSingleGraph S, H.Contains G ∧ (H.ReadsAgree Corpus y O depth) ∧
        (∀ p∈D,H.Covers p) ∧ (G.GlobalFinite→H.GlobalFinite) ∧
        (∀ r i j,H.graph r i j → G.graph r i j ∨ (∀ hr : r.1=0,(printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2 ≠ [])) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G hN hG'
      by_cases ho : ∀ p∈D,G.Covers p
      · exact ⟨G,fun _ _ _ h=>h,hG',ho,id,fun _ _ _ h=>Or.inl h⟩
      obtain ⟨p,hP,hF,hReady⟩ := printedRawRequests_next Deps D hDone G.Covers ho
      obtain ⟨K,hKG,hGood,hC,hGlobal,hW⟩ := printedActualCorpus_ordinary_ready_step hc tag E Q parts A hA hPool
        x y O depth G hG' hO p hReady hF
      have hin : missing K ⊂ missing G := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro q hq
          obtain ⟨hD',hNo⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hD',fun hg=>hNo (hKG.covers hg)⟩
        · intro eq
          have hOld : p∈missing G := Finset.mem_filter.mpr ⟨hP,hF⟩
          rw [←eq] at hOld
          exact (Finset.mem_filter.mp hOld).2 hC
      have hlt : (missing K).card<n := (Finset.card_lt_card hin).trans_eq hN
      obtain ⟨H,hHK,hH,hHD,hF',hNew⟩ := ih _ hlt K rfl hGood
      refine ⟨H,hKG.trans hHK,hH,hHD,(fun h=>hF' (hGlobal h)),?_⟩
      intro r i j he
      exact (hNew _ _ _ he).elim (hW _ _ _) Or.inr
  exact build _ G rfl hG

end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_ready_step
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_finite_targets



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
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem PrintedOldPathBank.rung_successor (B : PrintedOldPathBank.{u,v} S) (p : B.index) (n : ℕ) :
    ∃ q, q+1=(B.rung p n).1 := S.successors (B.rank p) (B.lim p) n

theorem PrintedOldPathBank.rung_ne_base (B : PrintedOldPathBank.{u,v} S) (p : B.index) (n : ℕ) :
    (B.rung p n).1≠0 := by
  obtain ⟨q,hq⟩ := B.rung_successor p n
  exact fun h=>not_lt_zero ((lt_add_one q).trans_eq (hq.trans h))

theorem PrintedOldPathBank.rung_not_limit (B : PrintedOldPathBank.{u,v} S) (p : B.index) (n : ℕ) :
    ¬IsSuccLimit (B.rung p n).1 := by
  obtain ⟨q,hq⟩ := B.rung_successor p n
  exact fun h=>h.succ_ne q (by simpa only [Order.succ_eq_add_one] using hq)

def PrintedFiniteSingleGraph.freezeCompleted (G : PrintedFiniteSingleGraph S)
    (B : PrintedOldPathBank.{u,v} S) (top : B.index→ℕ)
    (hComplete : ∀ p n, G.complete.perm (B.rung p n) (B.src p n)=B.tgt p n) :
    PrintedFiniteSingleGraph S where
  graph r i j := G.graph r i j ∨ B.forced 0 top r i j
  finite r := by
    let f (q : ℕ×ℕ) := (r,q.1,q.2)
    have hF := (B.forced_finite 0 top).preimage (f:=f)
      (fun q _ q' _ e=> (Prod.mk.inj e).2)
    exact (G.finite r).union hF
  leftUnique r i j k hj hk := by
    have prop : ∀ m, (G.graph r i m ∨ B.forced 0 top r i m) → G.complete.perm r i=m := by
      intro m hm
      rcases hm with hm|⟨p,n,_,_,rfl,rfl,rfl⟩
      · exact G.complete_matches _ _ _ hm
      · exact hComplete p n
    exact (prop _ hj).symm.trans (prop _ hk)
  rightUnique r i j k hi hj := by
    have prop : ∀ m, (G.graph r m k ∨ B.forced 0 top r m k) → G.complete.perm r m=k := by
      intro m hm
      rcases hm with hm|⟨p,n,_,_,rfl,rfl,rfl⟩
      · exact G.complete_matches _ _ _ hm
      · exact hComplete p n
    exact (G.complete.perm r).injective ((prop _ hi).trans (prop _ hj).symm)
  ancestor r i j h p hp := by
    rcases h with h|h
    · exact Or.inl (G.ancestor _ _ _ h _ hp)
    · exact (B.forced_parentClosure 0 top G.graph (by intro i n he; omega) _ _ _ h _ hp).symm

theorem PrintedFiniteSingleGraph.freezeCompleted_globalFinite (G : PrintedFiniteSingleGraph S)
    (B : PrintedOldPathBank.{u,v} S) (top : B.index→ℕ)
    (hComplete : ∀ p n, G.complete.perm (B.rung p n) (B.src p n)=B.tgt p n)
    (hG : G.GlobalFinite) :
    (G.freezeCompleted B top hComplete).GlobalFinite := hG.union (B.forced_finite 0 top)

theorem PrintedFiniteSingleGraph.freezeCompleted_matches (G : PrintedFiniteSingleGraph S)
    (B : PrintedOldPathBank.{u,v} S) (top : B.index→ℕ)
    (hComplete : ∀ p n, G.complete.perm (B.rung p n) (B.src p n)=B.tgt p n)
    (r : Rank a) (i j : ℕ) (h : (G.freezeCompleted B top hComplete).graph r i j) :
    G.complete.perm r i=j := by
  rcases h with h|⟨p,n,_,_,rfl,rfl,rfl⟩
  · exact G.complete_matches _ _ _ h
  · exact hComplete p n

theorem PrintedFiniteSingleGraph.BitsAgree.of_completion_eq
    (G : PrintedFiniteSingleGraph S) (x y : Diagram (printedDiagramSpec S))
    (F : RawReindexing (printedDiagramSpec S))
    (hF : ∀ r i j, G.graph r i j→F.perm r i=j)
    (hEq : ∀ (q r : Rank a) (h : q.1+1=r.1) (i j k l : ℕ), G.graph r i j→G.graph q k l →
      printedRawBit S (F.map x) q r h j l=printedRawBit S y q r h j l) :
    G.BitsAgree x y := by
  intro q r h i j k l hr hq
  let read : PrintedRawFiniteRead L S := .bit q r h i j k l (printedRawBit S x q r h i k)
  have hh := PrintedRawFiniteRead.forces_target read x G.graph ⟨hr,hq⟩ rfl F hF
  change printedRawBit S (F.map x) q r h j l=printedRawBit S x q r h i k at hh
  exact hh.symm.trans (hEq _ _ _ _ _ _ _ hr hq)

theorem PrintedFiniteSingleGraph.extendForced_readsAgree
    (G : PrintedFiniteSingleGraph S) (B : PrintedOldPathBank.{u,v} S)
    (lo : ℕ) (top : B.index→ℕ)
    (hlo : B.separatedAt≤lo)
    (hSep : ∀ i : B.index,∀ n, lo≤n→n≤top i→∀ j k,¬G.graph (B.rung i n) j k)
    (hOld : ∀ i : B.index,∀ n,lo=n+1→G.graph (B.rung i n) (B.src i n) (B.tgt i n))
    (hOldNear : ∀ (p : B.index) n, lo≤n→n≤top p→∀ r i j,G.graph r i j →
      ((B.rung p n).1+1≠r.1) ∧ (r.1+1≠(B.rung p n).1))
    (hRungNear : ∀ (p q : B.index) n m, (B.rung p n).1+1≠(B.rung q m).1)
    (x y : Diagram (printedDiagramSpec S)) (O : PrintedRawSlot a→Set PrintedCantor)
    (depth : PrintedRawSlot a→ℕ)
    (hBase : G.BaseAgree x O) (hBits : G.BitsAgree x y)
    (hPaths : ∀ r i j, G.graph r i j → ∀ (hr : IsSuccLimit r.1) (n : ℕ), n<depth (r,j) →
      if n<lo then
        G.graph (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) (printedRawPath S x r hr i))
          (prefixRead n (S.words r n) (printedRawPath S y r hr j))
      else
        B.forced lo top (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) (printedRawPath S x r hr i))
          (prefixRead n (S.words r n) (printedRawPath S y r hr j))) :
    (G.extendForced B lo top hlo hSep hOld).ReadsAgree x y O depth := by
  refine ⟨?_,?_,?_⟩
  · intro r i j h hr
    rcases h with h|⟨p,n,_,_,rfl,rfl,rfl⟩
    · exact hBase _ _ _ h hr
    · exact False.elim (B.rung_ne_base p n hr)
  · intro q r e i j k l hr hq
    rcases hr with hr|⟨p,n,hlo',ht,rfl,rfl,rfl⟩ <;>
      rcases hq with hq|⟨p',n',hlo'',ht',rfl,rfl,rfl⟩
    · exact hBits q r e i j k l hr hq
    · exact False.elim ((hOldNear p' n' hlo'' ht' r i j hr).1 e)
    · exact False.elim ((hOldNear p n hlo' ht q k l hq).2 e)
    · exact False.elim (hRungNear p' p n' n e)
  · intro r i j h hr n hn
    rcases h with h|⟨p,k,_,_,rfl,rfl,rfl⟩
    · have he := hPaths r i j h hr n hn
      split at he
      · exact Or.inl he
      · exact Or.inr he
    · exact False.elim (B.rung_not_limit p k hr)

theorem PrintedFiniteSingleGraph.extendForced_globalFinite
    (G : PrintedFiniteSingleGraph S) (B : PrintedOldPathBank.{u,v} S)
    (lo : ℕ) (top : B.index→ℕ)
    (hlo : B.separatedAt≤lo)
    (hSep : ∀ i : B.index,∀ n, lo≤n→n≤top i→∀ j k,¬G.graph (B.rung i n) j k)
    (hOld : ∀ i : B.index,∀ n,lo=n+1→G.graph (B.rung i n) (B.src i n) (B.tgt i n))
    (hG : G.GlobalFinite) : (G.extendForced B lo top hlo hSep hOld).GlobalFinite :=
  hG.union (B.forced_finite lo top)

end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.freezeCompleted_matches
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.extendForced_readsAgree

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def PrintedRawFiniteCylinder.usedSlot (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (p : PrintedRawSlot a) : Prop := p.1∈B.ranks ∧ p.2∈B.rows p.1

def PrintedRawFiniteCylinder.baseOpen (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (p : PrintedRawSlot a) : Set PrintedCantor :=
  if hr : p.1.1=0 then
    {f | ∀ n∈B.digits p.1 p.2, f n=printedRawBase S B.center p.1 hr p.2 n}
  else univ

theorem PrintedRawFiniteCylinder.baseOpen_open (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (p : PrintedRawSlot a) : IsOpen (B.baseOpen p) ∧ (B.baseOpen p).Nonempty := by
  unfold baseOpen
  split
  · rename_i hr
    constructor
    · have eq : {f : PrintedCantor | ∀ n∈B.digits p.1 p.2, f n=printedRawBase S B.center p.1 hr p.2 n} =
        ⋂ n : ↥(B.digits p.1 p.2), (fun f : PrintedCantor=>f n.1) ⁻¹'
          {printedRawBase S B.center p.1 hr p.2 n.1} := by
        ext f
        simp only [mem_setOf_eq,mem_iInter,mem_preimage,mem_singleton_iff]
        exact ⟨fun h n=>h _ n.2,fun h n hn=>h ⟨n,hn⟩⟩
      rw [eq]
      exact isOpen_iInter_of_finite fun n=>(isOpen_discrete _).preimage (continuous_apply n.1)
    · exact ⟨printedRawBase S B.center p.1 hr p.2,by simp⟩
  · exact ⟨isOpen_univ,⟨fun _=>false,Set.mem_univ _⟩⟩

def PrintedRawFiniteCylinder.depth (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (p : PrintedRawSlot a) : ℕ :=
  if B.usedSlot p then (B.digits p.1 p.2).sup id+1 else 0

theorem PrintedRawFiniteCylinder.depth_lt (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (r : Rank a) (i n : ℕ) (hr : r∈B.ranks) (hi : i∈B.rows r) (hn : n∈B.digits r i) :
    n<B.depth (r,i) := by
  have hh : B.usedSlot (r,i) := ⟨hr,hi⟩
  unfold depth
  rw [if_pos hh]
  exact (Finset.le_sup (f:=id) hn).trans_lt (Nat.lt_succ_self _)

def printedRawRowAndCols {a : Ordinal.{u}} {D : DiagramSpec a}
    (B : PrintedRawFiniteCylinder D) (r : Rank a) (i : ℕ) : Finset (PrintedRawSlot a) :=
  insert (r,i) (match D.shape r with
    | .successor p _ _ => (B.digits r i).image (fun j=>(p.1,j))
    | _ => ∅)

def PrintedRawFiniteCylinder.requestedSlots {a : Ordinal.{u}} {D : DiagramSpec a}
    (B : PrintedRawFiniteCylinder D) : Finset (PrintedRawSlot a) :=
  B.ranks.biUnion (fun r=>(B.rows r).biUnion (printedRawRowAndCols B r))

theorem PrintedRawFiniteCylinder.mem_requested_row {a : Ordinal.{u}} {D : DiagramSpec a}
    (B : PrintedRawFiniteCylinder D) (r : Rank a) (i : ℕ)
    (hr : r∈B.ranks) (hi : i∈B.rows r) : (r,i)∈B.requestedSlots :=
  Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_self _ _⟩⟩

theorem PrintedRawFiniteCylinder.mem_requested_col {a : Ordinal.{u}} {D : DiagramSpec a}
    (B : PrintedRawFiniteCylinder D) (r : Rank a) (i n : ℕ)
    (hr : r∈B.ranks) (hi : i∈B.rows r) (hn : n∈B.digits r i)
    (p : Before r) (h : p.1.1+1=r.1) (ps : Option (ParentSpec r))
    (e : D.shape r=.successor p h ps) : (p.1,n)∈B.requestedSlots := by
  refine Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_biUnion.mpr ⟨i,hi,?_⟩⟩
  unfold printedRawRowAndCols
  rw [e]
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun n=>(p.1,n)) hn)

theorem Shape.entryAgreeAt_cast {a : Ordinal.{u}} {r : Rank a} {sh sh' : Shape r}
    (e : sh=sh') (x y : sh.Entry) (n : ℕ) :
    sh.EntryAgreeAt x y n ↔
      sh'.EntryAgreeAt (Eq.mp (congrArg Shape.Entry e) x) (Eq.mp (congrArg Shape.Entry e) y) n := by
  cases e; rfl

set_option maxHeartbeats 1600000 in
/-- A finite packet carrying the exact requested source reads certifies
the actual open raw cylinder for every infinite completion. -/
theorem PrintedRawFiniteCylinder.forced_by_reads (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (G : PrintedFiniteSingleGraph S) (x : Diagram (printedDiagramSpec S))
    (hG : G.ReadsAgree x B.center B.baseOpen B.depth) (hC : ∀ p∈B.requestedSlots, G.Covers p)
    (F : RawReindexing (printedDiagramSpec S)) (hF : ∀ r i j,G.graph r i j→F.perm r i=j) :
    F.map x∈B.read := by
  intro r hr j hj n hn
  obtain ⟨i,hi⟩ := hC _ (B.mem_requested_row r j hr hj)
  have hi' : G.graph r i j := hi
  have goal (sh : Shape r) (hSh : (printedDiagramSpec S).shape r=sh) :
      sh.EntryAgreeAt (Eq.mp (congrArg Shape.Entry hSh) (B.center r j))
        (Eq.mp (congrArg Shape.Entry hSh) (F.map x r j)) n := by
    cases sh with
    | base h =>
      have hp := hG.1 r i j hi' h
      unfold PrintedRawFiniteCylinder.baseOpen at hp
      rw [dite_eq_left h] at hp
      have hp' : printedRawBase S x r h i n=printedRawBase S B.center r h j n := hp _ hn
      let D : PrintedRawFiniteRead L S := .base r h i j n (printedRawBase S B.center r h j n)
      have e := D.forces_target x G.graph hi' hp' F hF
      have eq : printedRawBase S (F.map x) r h j n=printedRawBase S B.center r h j n := e
      exact eq.symm
    | successor q h p =>
      obtain ⟨k,hk⟩ := hC _ (B.mem_requested_col r j n hr hj hn q h p hSh)
      have hk' : G.graph q.1 k n := hk
      have hp := hG.2.1 q.1 r h i j k n hi' hk'
      let D : PrintedRawFiniteRead L S := .bit q.1 r h i j k n (printedRawBit S B.center q.1 r h j n)
      have hT := D.forces_target x G.graph ⟨hi',hk'⟩ hp F hF
      have eq : printedRawBit S (F.map x) q.1 r h j n=printedRawBit S B.center q.1 r h j n := hT
      have eX := occurrenceReadRaw_bit printedRawReaderSpec S r (fun _=> F.map x) false r q h j n p hSh
      have eY := occurrenceReadRaw_bit printedRawReaderSpec S r (fun _=>B.center) false r q h j n p hSh
      exact eY.symm.trans (eq.symm.trans eX)
    | limit h ladder code =>
      let E := scheduleShape_limit S r h
      let p := prefixRead n (S.words r n) (printedRawPath S x r h i)
      let p' := prefixRead n (S.words r n) (printedRawPath S B.center r h j)
      have hp : G.graph (scheduleLadder L r h n).1 p p' :=
        hG.2.2 r i j hi' h n (B.depth_lt r j n hr hj hn)
      let D : PrintedRawFiniteRead L S := .path r h i j n p p'
      have hT := D.forces_target x G.graph ⟨hi',hp⟩ rfl F hF
      have eq : prefixRead n (S.words r n) (printedRawPath S (F.map x) r h j) = p' := hT
      have hh : printedRawPath S B.center r h j n=printedRawPath S (F.map x) r h j n :=
        congrFun ((S.words r n).injective eq.symm) (Fin.last n)
      exact (Shape.entryAgreeAt_cast hSh _ _ n).mp ((Shape.entryAgreeAt_cast E _ _ n).mpr hh)
  exact goal _ rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedRawFiniteCylinder.forced_by_reads



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem printedRawPath_transport (F : RawReindexing (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (i j n : ℕ) (h : F.perm r i=j) :
    prefixRead n (S.words r n) (printedRawPath S (F.map x) r hr j)=
      F.perm (scheduleLadder L r hr n).1 (prefixRead n (S.words r n) (printedRawPath S x r hr i)) := by
  let D : PrintedRawFiniteRead L S := .path r hr i j n
    (prefixRead n (S.words r n) (printedRawPath S x r hr i))
    (F.perm (scheduleLadder L r hr n).1 (prefixRead n (S.words r n) (printedRawPath S x r hr i)))
  exact D.forces_target x (fun r i j=>F.perm r i=j) ⟨h,rfl⟩ rfl F (fun _ _ _ h=>h)

theorem printedRawBase_transport (F : RawReindexing (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (hr : r.1=0)
    (i j : ℕ) (h : F.perm r i=j) :
    printedRawBase S (F.map x) r hr j=printedRawBase S x r hr i := by
  funext n
  let D : PrintedRawFiniteRead L S := .base r hr i j n (printedRawBase S x r hr i n)
  exact D.forces_target x (fun r i j=>F.perm r i=j) h rfl F (fun _ _ _ h=>h)

abbrev PrintedMatchedLimitSlot (G : PrintedFiniteSingleGraph S) :=
  {p : Rank a×ℕ×ℕ // G.graph p.1 p.2.1 p.2.2 ∧ IsSuccLimit p.1.1}

theorem PrintedMatchedLimitSlot.finite {G : PrintedFiniteSingleGraph S} (h : G.GlobalFinite) :
    Finite (PrintedMatchedLimitSlot G) :=
  (h.subset (fun _ h=>h.1)).to_subtype

set_option maxHeartbeats 4600000 in
theorem PrintedFiniteSingleGraph.freeze_before_refining
    (G : PrintedFiniteSingleGraph S) (hFin : G.GlobalFinite)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (x : Diagram (printedDiagramSpec S))
    (hDist : ∀ (r : Rank a) (hr : IsSuccLimit r.1), Injective (printedRawPath S x r hr)) :
    ∃ N : ℕ, ∃ G₀ : PrintedFiniteSingleGraph S, G₀.Contains G ∧ G₀.GlobalFinite ∧
      (∀ r i j,G₀.graph r i j→G.complete.perm r i=j) ∧
      (∀ r i j,G₀.graph r i j → (r.1=0) → G.graph r i j) ∧
      ∀ B : PrintedRawFiniteCylinder (printedDiagramSpec S),
        (∀ r i j, G.graph r i j → ∀ hr : r.1=0,
          printedRawBase S B.center r hr j=printedRawBase S (G.complete.map x) r hr j) →
        (∀ q r (h : q.1+1=r.1) i j k l, G₀.graph r i j → G₀.graph q k l →
          printedRawBit S B.center q r h j l=printedRawBit S (G.complete.map x) q r h j l) →
        (∀ r i j, G.graph r i j → ∀ hr : IsSuccLimit r.1,
          prefixRead N (S.words r N) (printedRawPath S B.center r hr j)=
            prefixRead N (S.words r N) (printedRawPath S (G.complete.map x) r hr j)) →
        ∃ H : PrintedFiniteSingleGraph S, H.Contains G₀ ∧ H.GlobalFinite ∧
          H.ReadsAgree x B.center B.baseOpen B.depth ∧
          (∀ r i j,H.graph r i j → (r.1=0) → G.graph r i j) := by
  let I := PrintedMatchedLimitSlot G
  have inst : Finite I := PrintedMatchedLimitSlot.finite hFin
  let r (p : I) := p.1.1
  let i (p : I) := p.1.2.1
  let j (p : I) := p.1.2.2
  let hr (p : I) : IsSuccLimit (r p).1 := p.2.2
  let X (p : I) := printedRawPath S x (r p) (hr p) (i p)
  let Y (z : Diagram (printedDiagramSpec S)) (p : I) := printedRawPath S z (r p) (hr p) (j p)
  let z := G.complete.map x
  let old : Set Ordinal.{u} := (fun p : Rank a×ℕ×ℕ=>p.1.1) '' {p | G.graph p.1 p.2.1 p.2.2}
  have hOld : old.Finite := hFin.image _
  let cmp (p q : I) := p≠q ∧ r p=r q
  have hDist' (p q : I) (h : cmp p q) : X p≠X q := by
    rcases p with ⟨⟨rp,ip,jp⟩,hp,hp'⟩
    rcases q with ⟨⟨rq,iq,jq⟩,hq,hq'⟩
    change _ ∧ rp=rq at h
    rcases h with ⟨hn,hEq⟩
    subst rq
    intro e
    have eq : ip=iq := hDist rp hp' e
    subst iq
    have eq : jp=jq := G.leftUnique rp ip jp jq hp hq
    subst jq
    exact hn rfl
  obtain ⟨N,hN⟩ := printedOldPath_freeze_geometry S hc gap r hr X old hOld k cmp hDist'
  let lo := N+1
  have hs (p q : I) (h : p≠q) (e : r p=r q) :
      prefixRead N (S.words (r p) N) (X p)≠prefixRead N (S.words (r p) N) (X q) :=
    (hN N le_rfl).2.2.2.1 p q ⟨h,e⟩
  have motion (p : I) (n : ℕ) :
      prefixRead n (S.words (r p) n) (Y z p)=
        G.complete.perm (scheduleLadder L (r p) (hr p) n).1 (prefixRead n (S.words (r p) n) (X p)) :=
    printedRawPath_transport G.complete x (r p) (hr p) (i p) (j p) n
      (G.complete_matches _ _ _ p.2.1)
  have hRight (p q : I) (h : p≠q) (e : r p=r q) :
      prefixRead N (S.words (r p) N) (Y z p)≠prefixRead N (S.words (r p) N) (Y z q) := by
    intro he
    apply hs p q h e
    have hq := motion q N
    have hp := motion p N
    have eR : (scheduleLadder L (r p) (hr p) N).1 = (scheduleLadder L (r q) (hr q) N).1 :=
      (show ∀ (r s : Rank a), r=s → ∀ (h : IsSuccLimit r.1) (hs : IsSuccLimit s.1),
          (scheduleLadder L r h N).1=(scheduleLadder L s hs N).1 from
        fun r s he h hs=>by subst s; rfl) _ _ e _ _
    have eWord := congrArg (fun r : Rank a=>S.words r N) e
    rw [←eWord,←eR] at hq
    exact (G.complete.perm (scheduleLadder L (r p) (hr p) N).1).injective (hp.symm.trans (he.trans hq))
  let B₀ : PrintedOldPathBank S := ⟨I,inst,r,hr,X,Y z,N,hs,hRight⟩
  have hF : ∀ p n, G.complete.perm (B₀.rung p n) (B₀.src p n)=B₀.tgt p n :=
    fun p n=>(motion p n).symm
  let G₀ := G.freezeCompleted B₀ (fun _=>N) hF
  have hGc : G₀.Contains G := fun _ _ _ h=>Or.inl h
  have h0f : G₀.GlobalFinite := G.freezeCompleted_globalFinite _ _ hF hFin
  have h0m : ∀ r i j,G₀.graph r i j→G.complete.perm r i=j :=
    fun r i j h=>G.freezeCompleted_matches _ _ hF r i j h
  have h0b : ∀ r i j,G₀.graph r i j → (r.1=0) → G.graph r i j := by
    intro r i j h he
    rcases h with h|⟨p,n,_,_,rfl,rfl,rfl⟩
    · exact h
    · exact False.elim (B₀.rung_ne_base p n he)
  refine ⟨N,G₀,hGc,h0f,h0m,h0b,?_⟩
  intro B hb hbit hp
  let y := B.center
  have sameAt (p : I) (n : ℕ) (hn : n≤N) :
      prefixRead n (S.words (r p) n) (Y y p)=prefixRead n (S.words (r p) n) (Y z p) := by
    have e := hp (r p) (i p) (j p) p.2.1 (hr p)
    apply congrArg (S.words (r p) n)
    funext k
    exact congrFun ((S.words (r p) N).injective e) ⟨k.1,k.2.trans_le (Nat.succ_le_succ hn)⟩
  have hYRight (p q : I) (h : p≠q) (e : r p=r q) :
      prefixRead N (S.words (r p) N) (Y y p)≠prefixRead N (S.words (r p) N) (Y y q) := by
    have ee := sameAt q N le_rfl
    have eWord := congrArg (fun r : Rank a=>S.words r N) e
    rw [←eWord] at ee
    rw [sameAt p N le_rfl,ee]
    exact hRight p q h e
  let D : PrintedOldPathBank S := ⟨I,inst,r,hr,X,Y y,N,hs,hYRight⟩
  let top (p : I) := max N (B.depth (r p,j p))
  have old_graph (p : I) (n : ℕ) (hn : n≤N) : G₀.graph (D.rung p n) (D.src p n) (D.tgt p n) := by
    have e : D.tgt p n=B₀.tgt p n := sameAt p n hn
    rw [e]
    exact Or.inr ⟨p,n,Nat.zero_le _,hn,rfl,rfl,rfl⟩
  have sepNear (p : I) (n : ℕ) (hn : lo≤n) (t : Rank a) (i j : ℕ)
      (h : G₀.graph t i j) :
      D.rung p n≠t ∧ ((D.rung p n).1+1≠t.1) ∧ (t.1+1≠(D.rung p n).1) := by
    rcases h with h|⟨q,m,_,hm,rfl,rfl,rfl⟩
    · have hx : t.1∈old := ⟨(t,i,j),h,rfl⟩
      have hh := (hN n ((Nat.le_succ _).trans hn)).2.1 p t.1 hx
      exact ⟨fun e=>hh.1 (congrArg Subtype.val e),hh.2.2,fun e=>hh.2.1 e.symm⟩
    · refine ⟨?_,?_,?_⟩
      · intro e
        have ee : D.rung p n=D.rung q m := e
        have en := (D.occurrence_same ee).2
        change m≤N at hm
        change N+1≤n at hn
        omega
      · exact printedAddressRungs_no_adjacent gap (r p) (r q) (hr p) (hr q) n m
      · exact printedAddressRungs_no_adjacent gap (r q) (r p) (hr q) (hr p) m n
  have hSep (p : I) (n : ℕ) (hn : lo≤n) (_ : n≤top p) (i j : ℕ) :
      ¬G₀.graph (D.rung p n) i j :=
    fun h=>(sepNear p n hn _ i j h).1 rfl
  have hBoundary (p : I) (n : ℕ) (h : lo=n+1) : G₀.graph (D.rung p n) (D.src p n) (D.tgt p n) :=
    old_graph p n (by dsimp only [lo] at h; omega)
  have hForwardBits : G₀.BitsAgree x y := PrintedFiniteSingleGraph.BitsAgree.of_completion_eq G₀ x y G.complete h0m
    (fun q r h i j k l h₁ h₂=>(hbit q r h i j k l h₁ h₂).symm)
  have hB : G₀.BaseAgree x B.baseOpen := by
    intro r i j h hr
    have e := hb r i j (h0b _ _ _ h hr) hr
    rw [printedRawBase_transport G.complete x r hr i j (h0m _ _ _ h)] at e
    unfold PrintedRawFiniteCylinder.baseOpen
    rw [dite_eq_left hr,e]
    simp
  let H := G₀.extendForced D lo top (Nat.le_succ _) hSep hBoundary
  refine ⟨H,fun _ _ _ h=>Or.inl h,G₀.extendForced_globalFinite D lo top _ _ _ h0f,?_,?_⟩
  · refine G₀.extendForced_readsAgree D lo top (Nat.le_succ _) hSep hBoundary
      (fun p n hn _ r i j h=>(sepNear p n hn r i j h).2)
      (fun p q n m=>printedAddressRungs_no_adjacent gap (r p) (r q) (hr p) (hr q) n m)
      x y B.baseOpen B.depth hB hForwardBits ?_
    intro r i j h hr n hn
    have hG : G.graph r i j := by
      rcases h with h|⟨p,n,_,_,rfl,rfl,rfl⟩
      · exact h
      · exact False.elim (B₀.rung_not_limit p n hr)
    let p : I := ⟨(r,i,j),hG,hr⟩
    split
    · rename_i hlt
      exact old_graph p n (Nat.lt_succ_iff.mp hlt)
    · rename_i hlt
      exact ⟨p,n,Nat.le_of_not_gt hlt,(le_of_lt hn).trans (le_max_right _ _),rfl,rfl,rfl⟩
  · intro r i j h hr
    rcases h with h|⟨p,n,_,_,rfl,rfl,rfl⟩
    · exact h0b _ _ _ h hr
    · exact False.elim (D.rung_ne_base _ _ hr)

end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.freeze_before_refining

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def PrintedFiniteSingleGraph.frozenTest (G H : PrintedFiniteSingleGraph S) (N : ℕ)
    (z : Diagram (printedDiagramSpec S)) : Set (Diagram (printedDiagramSpec S)) :=
  {y | (∀ q r (h : q.1+1=r.1) i j k l, H.graph r i j → H.graph q k l →
          printedRawBit S y q r h j l=printedRawBit S z q r h j l) ∧
        (∀ r i j, G.graph r i j → ∀ hr : IsSuccLimit r.1,
          prefixRead N (S.words r N) (printedRawPath S y r hr j)=
            prefixRead N (S.words r N) (printedRawPath S z r hr j))}

theorem PrintedFiniteSingleGraph.mem_frozenTest (G H : PrintedFiniteSingleGraph S) (N : ℕ)
    (z : Diagram (printedDiagramSpec S)) : z∈G.frozenTest H N z :=
  ⟨fun _ _ _ _ _ _ _ _ _=>rfl,fun _ _ _ _ _=>rfl⟩

theorem PrintedFiniteSingleGraph.frozenTest_isClopen (G H : PrintedFiniteSingleGraph S) (N : ℕ)
    (z : Diagram (printedDiagramSpec S)) (hg : G.GlobalFinite) (hh : H.GlobalFinite) :
    IsClopen (G.frozenTest H N z) := by
  let I := {p : Rank a×ℕ×ℕ // H.graph p.1 p.2.1 p.2.2}
  haveI : Finite I := hh.to_subtype
  let J := PrintedMatchedLimitSlot G
  haveI : Finite J := PrintedMatchedLimitSlot.finite hg
  let bits (p q : I) := if h : q.1.1.1+1=p.1.1.1 then
      {y | printedRawBit S y q.1.1 p.1.1 h p.1.2.2 q.1.2.2=
         printedRawBit S z q.1.1 p.1.1 h p.1.2.2 q.1.2.2}
    else univ
  let paths (p : J) := {y | prefixRead N (S.words p.1.1 N) (printedRawPath S y p.1.1 p.2.2 p.1.2.2)=
    prefixRead N (S.words p.1.1 N) (printedRawPath S z p.1.1 p.2.2 p.1.2.2)}
  have hEq : G.frozenTest H N z=(⋂ p : I,⋂ q : I,bits p q) ∩ ⋂ p : J, paths p := by
    ext y
    simp only [PrintedFiniteSingleGraph.frozenTest,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hbi,hpa⟩
      refine ⟨?_,fun p=>hpa _ _ _ p.2.1 p.2.2⟩
      intro p q
      unfold bits
      split
      · exact hbi _ _ _ _ _ _ _ p.2 q.2
      · exact mem_univ _
    · rintro ⟨hbi,hpa⟩
      refine ⟨?_,?_⟩
      · intro q r h i j k l hR hQ
        have he := hbi (⟨(r,i,j),hR⟩ : I) (⟨(q,k,l),hQ⟩ : I)
        simpa only [bits,dite_eq_left h,mem_ofPred_eq] using he
      · exact fun r i j h hr=>hpa (⟨(r,i,j),h,hr⟩ : J)
  rw [hEq]
  refine IsClopen.inter (isClopen_iInter_of_finite fun p=>isClopen_iInter_of_finite fun q=>?_)
    (isClopen_iInter_of_finite fun p=>?_)
  · unfold bits
    split
    · rename_i h
      let d : PrintedRawFiniteRead L S := .bit q.1.1 p.1.1 h p.1.2.2 p.1.2.2 q.1.2.2 q.1.2.2
        (printedRawBit S z q.1.1 p.1.1 h p.1.2.2 q.1.2.2)
      exact d.sourceHolds_isClopen
    · exact isClopen_univ
  · let d : PrintedRawFiniteRead L S := .path p.1.1 p.2.2 p.1.2.2 p.1.2.2 N
      (prefixRead N (S.words p.1.1 N) (printedRawPath S z p.1.1 p.2.2 p.1.2.2)) 0
    exact d.sourceHolds_isClopen

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.frozenTest_isClopen



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem printedSingleBottomPayloadSplit_reads
    (r : Rank a) (hr : r.1=0) {n : ℕ} (e : Fin n↪ℕ)
    (x : Diagram (printedDiagramSpec S)) (i : Fin n) :
    (printedSingleBottomPayloadSplit S r hr e x).1 i=printedRawBase S x r hr (e i) := by
  unfold printedSingleBottomPayloadSplit
  rw [Homeomorph.trans_apply,printedFinitePiPayloadSplit_read]
  have eq (sh : Shape r) (h : sh=.base hr) (d : sh.Entry) :
      (Eq.ndrec (a:=Shape.base hr) (motive:=fun t : Shape r=>t.Entry ≃ₜ PrintedCantor)
        (Homeomorph.refl PrintedCantor) h.symm) d=Eq.mp (congrArg Shape.Entry h) d := by
    subst sh
    rfl
  exact eq ((printedDiagramSpec S).shape r) (shape_at_base _ hr) (x r (e i))

theorem PrintedSingleOpenFamily.test_in_bottom_section (F : PrintedSingleOpenFamily S)
    (hc : Countable (Rank a)) (Q : PrintedBottomWordCode)
    (hSupport : (F.payloadRequest hc : PrintedGoodPayloadRequests.{z,u+1}).Supports Q)
    (G : PrintedFiniteSingleGraph S) (x : Diagram (printedDiagramSpec S))
    (hDistinct : Injective (printedRawBase S x F.bottom F.zero))
    (hCode : ∀ i, ∃ m n w, printedRawBase S x F.bottom F.zero i=Q.encode m n w)
    (ν : ℕ) (V : Set (Diagram (printedDiagramSpec S))) (hV : IsOpen V)
    (hx : G.complete.map x ∈ V) :
    ∃ y∈ F.test ν ∩ V, ∀ r i j, G.graph r i j → ∀ hr : r.1=0,
        printedRawBase S y r hr j=printedRawBase S (G.complete.map x) r hr j := by
  let b := F.bottom
  let db := F.zero
  let z := G.complete.map x
  let U := (G.finite b).toFinset.image Prod.snd
  let em := (Fintype.equivFin (↥U)).symm
  let e : Fin (Fintype.card (↥U))↪ℕ := em.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let M := printedSingleBottomPayloadSplit S b db e
  let w0 := (M z).1
  let y0 := (M z).2
  have hRange (i : ℕ) (hi : i∈U) : ∃ k, e k=i := by
    exact ⟨em.symm ⟨i,hi⟩,congrArg Subtype.val (em.apply_symm_apply _)⟩
  have hw (k) : w0 k=printedRawBase S x b db ((G.complete.perm b).symm (e k)) :=
    (printedSingleBottomPayloadSplit_reads b db e z k).trans
      (printedRawBase_transport G.complete x b db _ _ (Equiv.apply_symm_apply _ _))
  have hM : ∀ k, ∃ m n w, w0 k=Q.encode m n w := by
    intro k
    rw [hw]
    exact hCode _
  choose m n w hW using hM
  have hW' : w0=(fun k=>Q.encode (m k) (n k) (w k)) := funext hW
  have hI : Injective (fun k=>Q.encode (m k) (n k) (w k)) := by
    rw [←hW']
    intro i j h
    exact e.injective ((G.complete.perm b).symm.injective (hDistinct ((hw i).symm.trans (h.trans (hw j)))))
  have hSupp := (hSupport ⟨ν,_,e⟩ m n w hI).2
  have hD : Dense {f | M.symm (w0,f)∈F.test ν} := by
    rw [hW']
    exact hSupp
  let H := {y | M.symm (w0,y)∈V}
  have hH : IsOpen H :=
    hV.preimage (M.continuous_symm.comp (continuous_const.prodMk continuous_id))
  have hY : y0∈H := by
    change M.symm ((M z).1,(M z).2)∈V
    simpa only [Prod.eta,M.symm_apply_apply] using hx
  obtain ⟨f,hf,hF⟩ := hD.inter_open_nonempty H hH ⟨y0,hY⟩
  let y := M.symm (w0,f)
  refine ⟨y,⟨hF,hf⟩,?_⟩
  intro r i j h hr
  have eR : r=b := Subtype.ext (hr.trans db.symm)
  subst r
  have hj : j∈U := Finset.mem_image.mpr ⟨(i,j),(G.finite b).mem_toFinset.mpr h,rfl⟩
  obtain ⟨k,hk⟩ := hRange j hj
  rw [←hk]
  rw [←printedSingleBottomPayloadSplit_reads b db e y k,←printedSingleBottomPayloadSplit_reads b db e z k]
  change (M y).1 k=w0 k
  rw [M.apply_symm_apply]

section
variable (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (hT : ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
      ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C))
    (x : Diagram (printedDiagramSpec S))

local notation "Corpus" => printedConcreteMasterCorpus S hc tag E Q
  (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x

theorem printedActualCorpus_base_is_coded (r : Rank a) (hr : r.1=0) (i : ℕ) :
    ∃ m n w, printedRawBase S Corpus r hr i=Q.encode m n w := by
  let e := shape_at_base ((printedDiagramSpec S).shape r) hr
  change ∃ m n w, Eq.mp (congrArg Shape.Entry e) (Corpus r i)=Q.encode m n w
  rw [printedConcreteMasterCorpus_base_read S hc tag E Q _ r hr e x i]
  unfold printedCorpusBottom printedBottomBodyReal
  exact ⟨_,_,_,rfl⟩

include hPool in
private theorem printedActualCorpus_open_has_pool (O : Set PrintedCantor) (hO : IsOpen O)
    (hN : O.Nonempty) : ∃ part, ∀ m∈printedLookupCylinderPartition part, ∀ n z, Q.encode m n z∈O := by
  obtain ⟨part,h⟩ := printedLookupPool_refines_every_open O hO hN
  exact ⟨part,fun m hm n z=>h (hPool part m n z hm)⟩

include hT in
theorem printedActualCorpus_raw_paths_injective (r : Rank a) (hr : IsSuccLimit r.1) :
    Injective (printedRawPath S Corpus r hr) := by
  intro i j h
  apply printedConcreteMasterCorpus_mem_generic S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) hT x r
  exact (Equiv.cast (congrArg Shape.Entry (scheduleShape_limit S r hr))).injective h

include hT in
theorem printedActualCorpus_raw_base_injective (r : Rank a) (hr : r.1=0) :
    Injective (printedRawBase S Corpus r hr) := by
  intro i j h
  apply printedConcreteMasterCorpus_mem_generic S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) hT x r
  exact (Equiv.cast (congrArg Shape.Entry (shape_at_base ((printedDiagramSpec S).shape r) hr))).injective h

def PrintedFiniteSingleGraph.empty : PrintedFiniteSingleGraph S where
  graph _ _ _ := False
  finite _ := Set.finite_empty
  leftUnique _ _ _ _ h _ := False.elim h
  rightUnique _ _ _ _ h _ := False.elim h
  ancestor _ _ _ h _ _ := False.elim h

theorem PrintedFiniteSingleGraph.empty_globalFinite : (PrintedFiniteSingleGraph.empty (S:=S)).GlobalFinite :=
  Set.finite_empty

include hA hPool in
set_option maxHeartbeats 1300000 in
theorem printedActualCorpus_single_first_open
    (V : Set (Diagram (printedDiagramSpec S))) (hV : IsOpen V) (hN : V.Nonempty) :
    ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧
      (∀ r i j, H.graph r i j → (r.1=0) →
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2≠[]) ∧
      (∀ F : RawReindexing (printedDiagramSpec S), (∀ r i j,H.graph r i j→F.perm r i=j) →
        F.map Corpus∈V) := by
  obtain ⟨u,hu⟩ := hN
  obtain ⟨B,_,hBW⟩ := printedRawFiniteCylinder_refine u hV hu
  let G : PrintedFiniteSingleGraph S := PrintedFiniteSingleGraph.empty
  have hG : G.ReadsAgree Corpus B.center B.baseOpen B.depth := by
    exact ⟨fun _ _ _ h=>False.elim h,fun _ _ _ _ _ _ _ h=>False.elim h,fun _ _ _ h=>False.elim h⟩
  obtain ⟨H,_,hR,hAll,hFin,hSafe⟩ := printedActualCorpus_ordinary_finite_targets
      hc tag E Q printedLookupCylinderPartition A hA (printedActualCorpus_open_has_pool Q hPool)
      x B.center B.baseOpen B.depth B.requestedSlots B.baseOpen_open G hG
  refine ⟨H,hFin PrintedFiniteSingleGraph.empty_globalFinite,?_,?_⟩
  · intro r i j h hr
    exact ((hSafe r i j h).resolve_left (fun h=>h)) hr
  · intro F hF
    exact hBW (B.forced_by_reads H Corpus hR
      (fun p hp=>hAll p (printedRawRequestsClosed_contains _ hp)) F hF)

include hA hPool hT in
set_option maxHeartbeats 2100000 in
theorem printedActualCorpus_single_dense_open
    (family : PrintedSingleOpenFamily S)
    (hSupport : (family.payloadRequest hc : PrintedGoodPayloadRequests.{z,u+1}).Supports Q)
    (gap : PrintedWidthTwo (L:=L) a) (n : ℕ)
    (G : PrintedFiniteSingleGraph S) (hG : G.GlobalFinite) :
    ∃ H : PrintedFiniteSingleGraph S, H.Contains G ∧ H.GlobalFinite ∧
      (∀ r i j, H.graph r i j → (r.1=0) → G.graph r i j ∨
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2≠[]) ∧
      (∀ F : RawReindexing (printedDiagramSpec S), (∀ r i j,H.graph r i j→F.perm r i=j) →
        F.map Corpus∈family.test n) := by
  obtain ⟨N,G₀,h00,h0f,h0m,h0b,hRef⟩ := G.freeze_before_refining hG hc gap family.bottom Corpus
    (printedActualCorpus_raw_paths_injective hc tag E Q A hT x)
  let V := G.frozenTest G₀ N (G.complete.map Corpus)
  have hV : IsOpen V := (G.frozenTest_isClopen G₀ N _ hG h0f).2
  obtain ⟨y,⟨hy,hV'⟩,hBase⟩ := family.test_in_bottom_section hc Q hSupport G Corpus
    (printedActualCorpus_raw_base_injective hc tag E Q A hT x family.bottom family.zero)
    (printedActualCorpus_base_is_coded hc tag E Q A x family.bottom family.zero)
    n V hV (G.mem_frozenTest G₀ N _)
  obtain ⟨B,eB,hTest⟩ := printedRawFiniteCylinder_refine y (family.hOpen n) hy
  have hBottom' := hBase
  have hBits := hV'.1
  have hPaths := hV'.2
  rw [←eB] at hBottom' hBits hPaths
  obtain ⟨K,hKG,hKf,hKr,hKb⟩ := hRef B hBottom' hBits hPaths
  obtain ⟨H,hHK,hHr,hAll,hFin,hSafe⟩ := printedActualCorpus_ordinary_finite_targets
      hc tag E Q printedLookupCylinderPartition A hA (printedActualCorpus_open_has_pool Q hPool)
      x B.center B.baseOpen B.depth B.requestedSlots B.baseOpen_open K hKr
  refine ⟨H,(h00.trans hKG).trans hHK,hFin hKf,?_,?_⟩
  · intro r i j h hr
    exact (hSafe r i j h).elim (fun hk=>Or.inl (hKb r i j hk hr)) (fun he=>Or.inr (he hr))
  · intro F hF
    exact hTest (B.forced_by_reads H Corpus hHr
      (fun p hp=>hAll p (printedRawRequestsClosed_contains _ hp)) F hF)

end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleOpenFamily.test_in_bottom_section
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_first_open
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_dense_open



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem PrintedRawFiniteRead.countable [Countable (Rank a)] :
    Countable (PrintedRawFiniteRead L S) := by
  let code : PrintedRawFiniteRead L S→ℕ×Rank a×Rank a×ℕ×ℕ×ℕ×ℕ×ℕ×Bool
    | .base r _ i j d v => (0,r,r,i,j,d,0,0,v)
    | .bit q r _ i j k l v => (1,q,r,i,j,k,l,0,v)
    | .path r _ i j n p q => (2,r,r,i,j,n,p,q,false)
  refine Function.Injective.countable (f:=code) ?_
  intro x y he
  cases x <;> cases y <;> simp [code] at he <;> aesop

def PrintedFiniteSingleGraph.toPacket
    (G : {G : PrintedFiniteSingleGraph S // G.GlobalFinite}) : Finset (Rank a×ℕ×ℕ) :=
  G.2.toFinset

theorem PrintedFiniteSingleGraph.toPacket_injective :
    Injective (PrintedFiniteSingleGraph.toPacket (S:=S)) := by
  intro p q hp
  apply Subtype.ext
  have e : p.1.graph=q.1.graph := by
    funext r i j
    apply propext
    change (r,i,j)∈{v | p.1.graph v.1 v.2.1 v.2.2} ↔
      (r,i,j)∈{v | q.1.graph v.1 v.2.1 v.2.2}
    rw [←p.2.mem_toFinset,←q.2.mem_toFinset]
    exact Iff.of_eq (congrArg (fun G : Finset (Rank a×ℕ×ℕ)=>(r,i,j)∈G) hp)
  rcases p with ⟨⟨p,p₀,p₁,p₂,p₃⟩,hp⟩
  rcases q with ⟨⟨q,q₀,q₁,q₂,q₃⟩,hq⟩
  dsimp only at e
  subst q
  rfl

theorem PrintedFiniteSingleGraph.global_countable [Countable (Rank a)] :
    Countable {G : PrintedFiniteSingleGraph S // G.GlobalFinite} :=
  PrintedFiniteSingleGraph.toPacket_injective.countable

structure PrintedSingleCertificate (S : PrintedSchedule L a) where
  packet : {G : PrintedFiniteSingleGraph S // G.GlobalFinite}
  reads : List (PrintedRawFiniteRead L S)
  valid : ∀ d∈reads,d.respectsMatch packet.1.graph

theorem PrintedSingleCertificate.countable [Countable (Rank a)] :
    Countable (PrintedSingleCertificate S) := by
  haveI : Countable (PrintedRawFiniteRead L S) := PrintedRawFiniteRead.countable
  haveI : Countable {G : PrintedFiniteSingleGraph S // G.GlobalFinite} := PrintedFiniteSingleGraph.global_countable
  exact Function.Injective.countable (f:=fun c : PrintedSingleCertificate S => (c.packet,c.reads))
    (fun p q h=>by cases p; cases q; cases h; rfl)

def PrintedSingleCertificate.sourceTest (C : PrintedSingleCertificate S) :
    Set (Diagram (printedDiagramSpec S)) := {x | ∀ d∈C.reads,d.sourceHolds x}

def PrintedSingleCertificate.targetTest (C : PrintedSingleCertificate S) :
    Set (Diagram (printedDiagramSpec S)) := {y | ∀ d∈C.reads,d.targetHolds y}

theorem PrintedSingleCertificate.sourceTest_clopen (C : PrintedSingleCertificate S) :
    IsClopen C.sourceTest := by
  have e : C.sourceTest = ⋂ d : ↥C.reads.toFinset, {z | d.1.sourceHolds z} := by
    ext z
    simp only [PrintedSingleCertificate.sourceTest,mem_ofPred_eq,mem_iInter]
    exact ⟨fun h d=>h d.1 (List.mem_toFinset.mp d.2),fun h d hd=>h ⟨d,List.mem_toFinset.mpr hd⟩⟩
  rw [e]
  exact isClopen_iInter_of_finite fun d=>d.1.sourceHolds_isClopen

theorem PrintedSingleCertificate.forces_target (C : PrintedSingleCertificate S)
    (x : Diagram (printedDiagramSpec S)) (hx : x∈C.sourceTest)
    (F : RawReindexing (printedDiagramSpec S))
    (hF : ∀ r i j,C.packet.1.graph r i j→F.perm r i=j) :
    F.map x∈C.targetTest :=
  fun d hd=>d.forces_target x _ (C.valid d hd) (hx d hd) F hF

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleCertificate.countable
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleCertificate.forces_target

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

set_option maxHeartbeats 2300000 in
theorem PrintedRawFiniteCylinder.compile_read (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (G : PrintedFiniteSingleGraph S) (x : Diagram (printedDiagramSpec S))
    (hG : G.ReadsAgree x B.center B.baseOpen B.depth) (hC : ∀ p∈B.requestedSlots, G.Covers p)
    (r : Rank a) (hr : r∈B.ranks) (j : ℕ) (hj : j∈B.rows r) (n : ℕ) (hn : n∈B.digits r j) :
    ∃ d : PrintedRawFiniteRead L S, d.respectsMatch G.graph ∧ d.sourceHolds x ∧
      ∀ z : Diagram (printedDiagramSpec S), d.targetHolds z →
        ((printedDiagramSpec S).shape r).EntryAgreeAt (B.center r j) (z r j) n := by
  obtain ⟨i,hi⟩ := hC _ (B.mem_requested_row r j hr hj)
  have hi' : G.graph r i j := hi
  have all (sh : Shape r) (hSh : (printedDiagramSpec S).shape r=sh) :
      ∃ d : PrintedRawFiniteRead L S, d.respectsMatch G.graph ∧ d.sourceHolds x ∧
        ∀ z : Diagram (printedDiagramSpec S), d.targetHolds z → sh.EntryAgreeAt
          (Eq.mp (congrArg Shape.Entry hSh) (B.center r j))
          (Eq.mp (congrArg Shape.Entry hSh) (z r j)) n := by
    cases sh with
    | base h =>
      have hp := hG.1 r i j hi' h
      unfold PrintedRawFiniteCylinder.baseOpen at hp
      rw [dite_eq_left h] at hp
      have hp' : printedRawBase S x r h i n=printedRawBase S B.center r h j n := hp _ hn
      let d : PrintedRawFiniteRead L S := .base r h i j n (printedRawBase S B.center r h j n)
      refine ⟨d,hi',hp',fun z hz=>?_⟩
      have eq : printedRawBase S z r h j n=printedRawBase S B.center r h j n := hz
      exact eq.symm
    | successor q h p =>
      obtain ⟨k,hk⟩ := hC _ (B.mem_requested_col r j n hr hj hn q h p hSh)
      have hk' : G.graph q.1 k n := hk
      have hp := hG.2.1 q.1 r h i j k n hi' hk'
      let d : PrintedRawFiniteRead L S := .bit q.1 r h i j k n (printedRawBit S B.center q.1 r h j n)
      refine ⟨d,⟨hi',hk'⟩,hp,fun z hz=>?_⟩
      have eq : printedRawBit S z q.1 r h j n=printedRawBit S B.center q.1 r h j n := hz
      have eX := occurrenceReadRaw_bit printedRawReaderSpec S r (fun _=>z) false r q h j n p hSh
      have eY := occurrenceReadRaw_bit printedRawReaderSpec S r (fun _=>B.center) false r q h j n p hSh
      exact eY.symm.trans (eq.symm.trans eX)
    | limit h ladder code =>
      let e := scheduleShape_limit S r h
      let p := prefixRead n (S.words r n) (printedRawPath S x r h i)
      let p' := prefixRead n (S.words r n) (printedRawPath S B.center r h j)
      have hp : G.graph (scheduleLadder L r h n).1 p p' :=
        hG.2.2 r i j hi' h n (B.depth_lt r j n hr hj hn)
      let d : PrintedRawFiniteRead L S := .path r h i j n p p'
      refine ⟨d,⟨hi',hp⟩,rfl,fun z hz=>?_⟩
      have eq : prefixRead n (S.words r n) (printedRawPath S z r h j)=p' := hz
      have hh : printedRawPath S B.center r h j n=printedRawPath S z r h j n :=
        congrFun ((S.words r n).injective eq.symm) (Fin.last n)
      exact (Shape.entryAgreeAt_cast hSh _ _ n).mp ((Shape.entryAgreeAt_cast e _ _ n).mpr hh)
  exact all _ rfl

theorem PrintedRawFiniteCylinder.compile_certificate
    (B : PrintedRawFiniteCylinder (printedDiagramSpec S))
    (G : PrintedFiniteSingleGraph S) (hf : G.GlobalFinite) (x : Diagram (printedDiagramSpec S))
    (hG : G.ReadsAgree x B.center B.baseOpen B.depth) (hC : ∀ p∈B.requestedSlots, G.Covers p) :
    ∃ C : PrintedSingleCertificate S, C.packet.1=G ∧ x∈C.sourceTest ∧ C.targetTest⊆B.read := by
  let I := Σ r : ↥B.ranks, Σ j : ↥(B.rows r.1), ↥(B.digits r.1 j.1)
  have h (u : I) := B.compile_read G x hG hC u.1.1 u.1.2 u.2.1.1 u.2.1.2 u.2.2.1 u.2.2.2
  choose d hd hs ht using h
  let l := (Finset.univ : Finset I).toList.map d
  have mem (u : I) : d u∈l := List.mem_map.mpr ⟨u,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  let C : PrintedSingleCertificate S := ⟨⟨G,hf⟩,l,fun k hk=>by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hk
    exact hd u⟩
  refine ⟨C,rfl,?_,?_⟩
  · intro k hk
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hk
    exact hs u
  · intro z hz r hr i hi n hn
    let u : I := ⟨⟨r,hr⟩,⟨i,hi⟩,⟨n,hn⟩⟩
    exact ht u z (hz _ (mem u))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedRawFiniteCylinder.compile_certificate

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
section
variable (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (hT : ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
      ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C))
    (x : Diagram (printedDiagramSpec S))

local notation "Corpus" => printedConcreteMasterCorpus S hc tag E Q
  (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x

include hA hPool in
set_option maxHeartbeats 1300000 in
theorem printedActualCorpus_single_first_certificate
    (V : Set (Diagram (printedDiagramSpec S))) (hV : IsOpen V) (hN : V.Nonempty) :
    ∃ C : PrintedSingleCertificate S, Corpus∈C.sourceTest ∧ C.targetTest⊆V ∧
      (∀ r i j, C.packet.1.graph r i j → (r.1=0) →
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2≠[]) := by
  obtain ⟨u,hu⟩ := hN
  obtain ⟨B,_,hBW⟩ := printedRawFiniteCylinder_refine u hV hu
  let G : PrintedFiniteSingleGraph S := PrintedFiniteSingleGraph.empty
  have hG : G.ReadsAgree Corpus B.center B.baseOpen B.depth := by
    exact ⟨fun _ _ _ h=>False.elim h,fun _ _ _ _ _ _ _ h=>False.elim h,fun _ _ _ h=>False.elim h⟩
  obtain ⟨H,_,hR,hAll,hFin,hSafe⟩ := printedActualCorpus_ordinary_finite_targets
      hc tag E Q printedLookupCylinderPartition A hA ((fun O hO hN=>by
        obtain ⟨p,hp⟩ := printedLookupPool_refines_every_open O hO hN
        exact ⟨p,fun m hm n w=>hp (hPool p m n w hm)⟩))
      x B.center B.baseOpen B.depth B.requestedSlots B.baseOpen_open G hG
  obtain ⟨C,eC,hC,hU⟩ := B.compile_certificate H (hFin PrintedFiniteSingleGraph.empty_globalFinite)
    Corpus hR (fun p hp=>hAll p (printedRawRequestsClosed_contains _ hp))
  refine ⟨C,hC,hU.trans hBW,?_⟩
  rw [eC]
  intro r i j h hr
  exact ((hSafe r i j h).resolve_left (fun h=>h)) hr

include hA hPool hT in
set_option maxHeartbeats 2100000 in
theorem printedActualCorpus_single_dense_certificate
    (family : PrintedSingleOpenFamily S)
    (hSupport : (family.payloadRequest hc : PrintedGoodPayloadRequests.{z,u+1}).Supports Q)
    (gap : PrintedWidthTwo (L:=L) a) (n : ℕ)
    (G : PrintedFiniteSingleGraph S) (hG : G.GlobalFinite) :
    ∃ C : PrintedSingleCertificate S, C.packet.1.Contains G ∧ Corpus∈C.sourceTest ∧
      C.targetTest⊆family.test n ∧
      (∀ r i j, C.packet.1.graph r i j → (r.1=0) → G.graph r i j ∨
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2≠[]) := by
  obtain ⟨N,G₀,h00,h0f,h0m,h0b,hRef⟩ := G.freeze_before_refining hG hc gap family.bottom Corpus
    (printedActualCorpus_raw_paths_injective hc tag E Q A hT x)
  let V := G.frozenTest G₀ N (G.complete.map Corpus)
  have hV : IsOpen V := (G.frozenTest_isClopen G₀ N _ hG h0f).2
  obtain ⟨y,⟨hy,hV'⟩,hBase⟩ := family.test_in_bottom_section hc Q hSupport G Corpus
    (printedActualCorpus_raw_base_injective hc tag E Q A hT x family.bottom family.zero)
    (printedActualCorpus_base_is_coded hc tag E Q A x family.bottom family.zero)
    n V hV (G.mem_frozenTest G₀ N _)
  obtain ⟨B,eB,hTest⟩ := printedRawFiniteCylinder_refine y (family.hOpen n) hy
  have hBottom' := hBase
  have hBits := hV'.1
  have hPaths := hV'.2
  rw [←eB] at hBottom' hBits hPaths
  obtain ⟨K,hKG,hKf,hKr,hKb⟩ := hRef B hBottom' hBits hPaths
  obtain ⟨H,hHK,hHr,hAll,hFin,hSafe⟩ := printedActualCorpus_ordinary_finite_targets
      hc tag E Q printedLookupCylinderPartition A hA ((fun O hO hN=>by
        obtain ⟨p,hp⟩ := printedLookupPool_refines_every_open O hO hN
        exact ⟨p,fun m hm n w=>hp (hPool p m n w hm)⟩))
      x B.center B.baseOpen B.depth B.requestedSlots B.baseOpen_open K hKr
  obtain ⟨C,eC,hC,hU⟩ := B.compile_certificate H (hFin hKf) Corpus hHr
    (fun p hp=>hAll p (printedRawRequestsClosed_contains _ hp))
  refine ⟨C,eC.symm ▸ (h00.trans hKG).trans hHK,hC,hU.trans hTest,?_⟩
  rw [eC]
  intro r i j h hr
  exact (hSafe r i j h).elim (fun hk=>Or.inl (hKb r i j hk hr)) (fun he=>Or.inr (he hr))

end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_first_certificate
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_dense_certificate



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedLeastFiniteIndex {X : Type s} [MeasurableSpace X] [TopologicalSpace X]
    (K : Set X) (P : ℕ→Set X)
    (hM : ∀ i,MeasurableSet (P i))
    (hOpen : ∀ i,IsClopen ((Subtype.val : K→X) ⁻¹' P i))
    (hE : ∀ x,∃ i,x∈P i) :
    ∃ f : X→ℕ, Measurable f ∧ ContinuousOn f K ∧
      ∀ x, x∈P (f x) ∧ ∀ n<f x, x∉P n := by
  let f : X→ℕ := fun x=>Nat.find (hE x)
  have h (n) : {x | f x=n} = P n ∩ ⋂ i : Fin n,(P i.1)ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff]
    rw [show f x=n ↔ x∈P n ∧ ∀ k<n,x∉P k from Nat.find_eq_iff _]
    exact and_congr_right' ⟨fun he k=>he k.1 k.2,fun he k hk=>he ⟨k,hk⟩⟩
  refine ⟨f,measurable_to_countable' (fun n=>?_),
    continuousOn_iff_continuous_restrict.mpr (continuous_discrete_rng.mpr fun n=>?_),
    fun x=>⟨Nat.find_spec (hE x),fun n hn=>Nat.find_min (hE x) hn⟩⟩
  · change MeasurableSet {x | f x=n}
    rw [h n]
    exact (hM n).inter (MeasurableSet.iInter fun i=>(hM i).compl)
  · change IsOpen ((Subtype.val : K→X) ⁻¹' {x | f x=n})
    rw [h n,preimage_inter,preimage_iInter]
    refine ((hOpen n).inter (isClopen_iInter_of_finite fun i=>?_)).2
    rw [preimage_compl]
    exact (hOpen i).compl

theorem printedLeastIndex_step_tests {X : Type s} [MeasurableSpace X] [TopologicalSpace X]
    (K : Set X) (P : ℕ→ℕ→Set X)
    (hM : ∀ i j,MeasurableSet (P i j))
    (hOpen : ∀ i j,IsClopen ((Subtype.val : K→X) ⁻¹' P i j))
    (old : X→ℕ) (hOld : Measurable old) (hOldC : ContinuousOn old K)
    (hE : ∀ x,∃ j,x∈P (old x) j) :
    ∃ next : X→ℕ, Measurable next ∧ ContinuousOn next K ∧
      ∀ x, x∈P (old x) (next x) ∧ ∀ j<next x, x∉P (old x) j := by
  let V (j : ℕ) := {x | x∈P (old x) j}
  have eq (j : ℕ) : V j=⋃ i : ℕ, {x | old x=i} ∩ P i j := by
    ext x
    simp only [V,mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h=>⟨old x,rfl,h⟩,fun ⟨i,hi,h⟩=>hi.symm ▸ h⟩
  refine printedLeastFiniteIndex K V (fun j=>?_) (fun j=>?_) hE
  · rw [eq j]
    exact MeasurableSet.iUnion fun i=>(hOld (measurableSet_singleton i)).inter (hM i j)
  · have hR := continuousOn_iff_continuous_restrict.mp hOldC
    have hPiece (i : ℕ) : IsClopen ((Subtype.val : K→X) ⁻¹' {x | old x=i}) :=
      (isClopen_discrete {i}).preimage hR
    have ho (P : ℕ→Set K) (hP : ∀ i,IsClopen (P i)) :
        IsOpen (⋃ i : ℕ, ((Subtype.val : K→X) ⁻¹' {x | old x=i}) ∩ P i) :=
      isOpen_iUnion fun i=>((hPiece i).inter (hP i)).2
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩
    · have he : ((Subtype.val : K→X) ⁻¹' V j)ᶜ =
          ⋃ i : ℕ, ((Subtype.val : K→X) ⁻¹' {x | old x=i}) ∩ ((Subtype.val : K→X) ⁻¹' P i j)ᶜ := by
        ext x
        simp only [mem_compl_iff,mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,V]
        exact ⟨fun h=>⟨old x.1,rfl,h⟩,fun ⟨i,hi,h⟩=>hi.symm ▸ h⟩
      rw [he]
      exact ho _ (fun i=>(hOpen i j).compl)
    · rw [eq j,preimage_iUnion]
      simpa only [preimage_inter] using ho (fun i=>(Subtype.val : K→X) ⁻¹' P i j) (fun i=>hOpen i j)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLeastIndex_step_tests

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedLeastCertificateTrace {X : Type s} [MeasurableSpace X] [TopologicalSpace X]
    (K : Set X) (I : ℕ→Set X) (P : ℕ→ℕ→ℕ→Set X) (valid : ℕ→X→ℕ→Prop)
    (hIM : ∀ i,MeasurableSet (I i))
    (hIC : ∀ i,IsClopen ((Subtype.val : K→X) ⁻¹' I i))
    (hPM : ∀ n i j,MeasurableSet (P n i j))
    (hPC : ∀ n i j,IsClopen ((Subtype.val : K→X) ⁻¹' P n i j))
    (hInit : ∀ x,∃ i,x∈I i) (hI : ∀ x i,x∈I i→valid 0 x i)
    (hStep : ∀ n x i,valid n x i→∃ j,x∈P n i j)
    (hGood : ∀ n x i j,valid n x i→x∈P n i j→valid (n+1) x j) :
    ∃ f : ℕ→X→ℕ, (∀ n,Measurable (f n) ∧ ContinuousOn (f n) K) ∧
      (∀ n x,valid n x (f n x)) ∧
      (∀ x,x∈I (f 0 x)) ∧
      (∀ n x,x∈P n (f n x) (f (n+1) x)) := by
  let State (n : ℕ) := {f : X→ℕ // Measurable f ∧ ContinuousOn f K ∧ ∀ x,valid n x (f x)}
  obtain ⟨f0,hm,hc,hF⟩ := printedLeastFiniteIndex K I hIM hIC hInit
  let F0 : State 0 := ⟨f0,hm,hc,fun x=>hI x _ (hF x).1⟩
  have step0 (n : ℕ) (f : State n) : ∃ g : State (n+1),∀ x,x∈P n (f.1 x) (g.1 x) := by
    obtain ⟨g,hm,hc,hN⟩ := printedLeastIndex_step_tests K (P n) (hPM n) (hPC n) f.1 f.2.1 f.2.2.1
      (fun x=>hStep n x _ (f.2.2.2 x))
    exact ⟨⟨g,hm,hc,fun x=>hGood n x _ _ (f.2.2.2 x) (hN x).1⟩,fun x=>(hN x).1⟩
  let trace : ∀ n, State n := Nat.rec F0 (fun n f=>(step0 n f).choose)
  refine ⟨fun n=>(trace n).1,fun n=>⟨(trace n).2.1,(trace n).2.2.1⟩,
    fun n=>(trace n).2.2.2,fun x=>(hF x).1,?_⟩
  exact fun n x=>(step0 n (trace n)).choose_spec x

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLeastCertificateTrace

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem printedRawSlotClosure_induction
    (deps : (p : PrintedRawSlot a)→Finset {q : PrintedRawSlot a // q.1.1<p.1.1})
    (P : PrintedRawSlot a→Prop) (hP : ∀ p, P p → ∀ q∈deps p,P q.1)
    (p : PrintedRawSlot a) (hp : P p) :
    ∀ q∈printedRawSlotClosure deps p,P q := by
  have hw : WellFounded (fun p z : PrintedRawSlot a=>p.1.1<z.1.1) :=
    InvImage.wf (fun q : PrintedRawSlot a=>q.1.1) (wellFounded_lt (α:=Ordinal.{u}))
  induction p using hw.induction with
  | h p ih =>
    intro q hq
    rw [printedRawSlotClosure] at hq
    rcases Finset.mem_insert.mp hq with e|h
    · exact e.symm ▸ hp
    · obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp h
      exact ih t.1.1 t.1.2 (hP p hp t.1 t.2) q ht

def PrintedFiniteSingleGraph.extendOnSources (G : PrintedFiniteSingleGraph S)
    (U : Finset (PrintedRawSlot a))
    (hU : ∀ r i, (r,i)∈U → ∀ p : ParentSpec r, (scheduleNode S r).parent=some p →
      (p.rank.1,p.parent i)∈U) :
    PrintedFiniteSingleGraph S where
  graph r i j := G.graph r i j ∨ ((r,i)∈U ∧ G.complete.perm r i=j)
  finite r := by
    let map (i : ℕ) := (i,G.complete.perm r i)
    have hh : {p : ℕ×ℕ | (r,p.1)∈U ∧ G.complete.perm r p.1=p.2}.Finite := by
      refine ((U.finite_toSet.image Prod.snd).image map).subset ?_
      rintro ⟨i,j⟩ ⟨h,e⟩
      exact ⟨i,⟨(r,i),h,rfl⟩,Prod.ext rfl e⟩
    exact (G.finite r).union hh
  leftUnique r i j k h₁ h₂ :=
    (h₁.elim (G.complete_matches r i j) And.right).symm.trans
      (h₂.elim (G.complete_matches r i k) And.right)
  rightUnique r i j k h₁ h₂ :=
    (G.complete.perm r).injective ((h₁.elim (G.complete_matches r i k) And.right).trans
      (h₂.elim (G.complete_matches r j k) And.right).symm)
  ancestor r i j h p hp := by
    rcases h with h|⟨h,e⟩
    · exact Or.inl (G.ancestor _ _ _ h _ hp)
    · have hc : parentSpec ((printedDiagramSpec S).shape r)=some p := by
        rw [(printedDiagramAddressData S).nodeParent]
        exact hp
      exact Or.inr ⟨hU _ _ h p hp,by
        rw [←e,G.complete.parent r p hc]⟩

theorem PrintedFiniteSingleGraph.extendOnSources_globalFinite (G : PrintedFiniteSingleGraph S)
    (hG : G.GlobalFinite) (U : Finset (PrintedRawSlot a))
    (hU : ∀ r i, (r,i)∈U → ∀ p : ParentSpec r, (scheduleNode S r).parent=some p →
      (p.rank.1,p.parent i)∈U) :
    (G.extendOnSources U hU).GlobalFinite := by
  let f (p : PrintedRawSlot a) := (p.1,p.2,G.complete.perm p.1 p.2)
  refine (hG.union (U.finite_toSet.image f)).subset ?_
  rintro ⟨r,i,j⟩ (h|⟨h,e⟩)
  · exact Or.inl h
  · exact Or.inr ⟨(r,i),h,Prod.ext rfl (Prod.ext rfl e)⟩

theorem PrintedFiniteSingleGraph.cover_source_with_parent (G : PrintedFiniteSingleGraph S)
    (hG : G.GlobalFinite) (slot : PrintedRawSlot a) (allowed : PrintedRawSlot a→Prop)
    (hAllowed : slot.1.1≠0 ∨ allowed slot) :
    ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G ∧
      (∃ j,H.graph slot.1 slot.2 j) ∧
      (∀ r i j,H.graph r i j → (r.1=0) → G.graph r i j ∨ allowed (r,i)) := by
  let deps := printedRawSlotPrereqs S (fun _=>∅)
  let U := printedRawSlotClosure deps slot
  have hU (r : Rank a) (i : ℕ) (h : (r,i)∈U) (p : ParentSpec r) (hp : (scheduleNode S r).parent=some p) :
      (p.rank.1,p.parent i)∈U :=
    printedRawSlotClosure_closed deps slot _ h _ (printedRawSlotPrereqs_parent S _ _ _ (by
      simp [printedRawSlotParent,hp]))
  have hNon (p : PrintedRawSlot a) : ∀ q∈deps p,q.1.1.1≠0 := by
    intro q hq
    unfold deps printedRawSlotPrereqs at hq
    simp only [Finset.empty_union] at hq
    cases e : (scheduleNode S p.1).parent with
    | none => simp [printedRawSlotParent,e] at hq
    | some z =>
      have hz : q.1 = (z.rank.1,z.parent p.2) := by
        simp [printedRawSlotParent,e] at hq
        exact congrArg Subtype.val hq
      have hps : parentSpec ((printedDiagramSpec S).shape p.1)=some z := by
        rw [(printedDiagramAddressData S).nodeParent]
        exact e
      rw [hz]
      exact (reserveParent_nonzero S p.1 z hps).2
  let H := G.extendOnSources U hU
  refine ⟨H,G.extendOnSources_globalFinite hG U hU,fun _ _ _ h=>Or.inl h,
    ⟨_,Or.inr ⟨printedRawSlotClosure_self deps slot,rfl⟩⟩,?_⟩
  intro r i j h hr
  rcases h with h|⟨h,e⟩
  · exact Or.inl h
  · have he := printedRawSlotClosure_induction deps (fun p=>p.1.1≠0∨allowed p)
      (fun p _ q h=>Or.inl (hNon p q h)) slot hAllowed (r,i) h
    exact Or.inr (he.resolve_left (fun h=>h hr))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.cover_source_with_parent


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem PrintedFiniteSingleGraph.insert_reserved_pair (G : PrintedFiniteSingleGraph S)
    (hG : G.GlobalFinite) (r : Rank a) (hr : r.1=0) (u v : ℕ) (hne : u≠v)
    (hu : ∀ j, ¬G.graph r u j) (hv : ∀ j, ¬G.graph r v j) (bit : Bool) :
    ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G ∧
      (∃ i j,H.graph r u i ∧ H.graph r v j ∧ (i<j ↔ bit=true)) ∧
      ∀ q i j,H.graph q i j → G.graph q i j ∨ (q=r ∧ (i=u ∨ i=v)) := by
  let U := (G.finite r).toFinset.image Prod.snd
  let n := U.sup id+1
  have fresh (j : ℕ) (h : n ≤ j) : ∀ i,¬G.graph r i j := by
    intro i he
    have hj : j∈U := Finset.mem_image.mpr ⟨(i,j),(G.finite r).mem_toFinset.mpr he,rfl⟩
    exact (not_le_of_gt (Nat.lt_add_one _)) (h.trans (Finset.le_sup (f:=id) hj))
  let i := if bit=true then n else n+1
  let j := if bit=true then n+1 else n
  have hi : n ≤ i := by unfold i; split <;> omega
  have hj : n ≤ j := by unfold j; split <;> omega
  have hneq : i≠j := by cases bit <;> simp [i,j]
  have hOrd : i < j ↔ bit=true := by cases bit <;> simp [i,j]
  have noP : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p → False := by
    intro p h
    have he : parentSpec ((printedDiagramSpec S).shape r)=some p := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact h
    exact (reserveParent_nonzero S r p he).1 hr
  let H₀ := G.insertPair r u i hu (fresh i hi) (fun p hp=>(noP p hp).elim)
  have hV : ∀ k,¬H₀.graph r v k := by
    intro k h
    rcases h with h|⟨_,e,_⟩
    · exact hv k h
    · exact hne e.symm
  have hJ : ∀ k,¬H₀.graph r k j := by
    intro k h
    rcases h with h|⟨_,_,e⟩
    · exact fresh j hj k h
    · exact hneq e.symm
  let H := H₀.insertPair r v j hV hJ (fun p hp=>(noP p hp).elim)
  refine ⟨H,H₀.insertPair_globalFinite _ _ _ _ _ _ (G.insertPair_globalFinite _ _ _ _ _ _ hG),
    fun _ _ _ h=>Or.inl (Or.inl h),⟨i,j,Or.inl (Or.inr ⟨rfl,rfl,rfl⟩),Or.inr ⟨rfl,rfl,rfl⟩,hOrd⟩,?_⟩
  intro q i j h
  rcases h with (h|⟨eq,he,_⟩)|⟨eq,he,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨eq,Or.inl he⟩
  · exact Or.inr ⟨eq,Or.inr he⟩

set_option maxHeartbeats 800000 in
theorem printedActualCorpus_single_cover_target
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (x : Diagram (printedDiagramSpec S))
    (G : PrintedFiniteSingleGraph S) (hG : G.GlobalFinite) (slot : PrintedRawSlot a) :
    ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G ∧ H.Covers slot ∧
      ∀ r i j, H.graph r i j → (r.1=0) → G.graph r i j ∨
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2≠[] := by
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
  let y := G.complete.map C
  let O (_ : PrintedRawSlot a) : Set PrintedCantor := univ
  let depth (_ : PrintedRawSlot a) : ℕ := 0
  have hReady : G.ReadsAgree C y O depth :=
    ⟨fun _ _ _ _ _=>mem_univ _,
      PrintedFiniteSingleGraph.BitsAgree.of_completion_eq G C y G.complete G.complete_matches
        (fun _ _ _ _ _ _ _ _ _=>rfl),fun _ _ _ _ _ _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨H,hC,_,hAll,hFin,hSafe⟩ := printedActualCorpus_ordinary_finite_targets
      hc tag E Q printedLookupCylinderPartition A hA (fun O hO hN=>by
        obtain ⟨p,hp⟩ := printedLookupPool_refines_every_open O hO hN
        exact ⟨p,fun m hm n w=>hp (hPool p m n w hm)⟩)
      x y O depth {slot} (fun _=>⟨isOpen_univ,⟨fun _=>false,mem_univ _⟩⟩) G hReady
  refine ⟨H,hFin hG,hC,hAll slot (printedRawRequestsClosed_contains _ (Finset.mem_singleton_self _)),?_⟩
  exact fun r i j h hr=>(hSafe r i j h).imp id (fun hv=>hv hr)

def printedReservedIndex (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (m : ℕ) : ℕ :=
  ((actualReserveReadyReindexing S hc E x).perm r).symm (Equiv.natSumNatEquivNat (.inl m))

theorem printedReservedIndex_injective (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (x : Diagram (printedDiagramSpec S))
    (r : Rank a) : Injective (printedReservedIndex hc E x r) :=
  ((actualReserveReadyReindexing S hc E x).perm r).symm.injective.comp
    (Equiv.natSumNatEquivNat.injective.comp Sum.inl_injective)

theorem printedReservedIndex_iff (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (x : Diagram (printedDiagramSpec S))
    (r : Rank a) (hr : r.1=0) (i m : ℕ) :
    i=printedReservedIndex hc E x r m ↔
      printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i=((),m,[]) := by
  unfold printedReservedIndex
  exact (((actualReserveReadyReindexing S hc E x).perm r).eq_symm_apply.trans
    (actualReserveReadyReindexing_iff S hc E x r hr i (.inl m)))

theorem printedReservedIndex_word_nonempty (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (x : Diagram (printedDiagramSpec S))
    (r : Rank a) (hr : r.1=0) (i : ℕ) :
    ((printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i).2.2≠[]) ↔
      ∀ m, i≠printedReservedIndex hc E x r m := by
  constructor
  · intro h m he
    exact h (congrArg (fun q : NumberedWordBody Unit => q.2.2)
      ((printedReservedIndex_iff hc E x r hr i m).mp he))
  · intro h he
    let b := printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i
    have hb : b=((),b.2.1,[]) := Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl he)
    exact h b.2.1 ((printedReservedIndex_iff hc E x r hr i b.2.1).mpr hb)

def PrintedFiniteSingleGraph.ReserveProgress (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (res : ℕ→ℕ) (n : ℕ) : Prop :=
  ∀ m, (∃ j,G.graph r (res m) j) ↔ m<2*n

def PrintedFiniteSingleGraph.ReserveOrder (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (res : ℕ→ℕ) (n : ℕ) (bit : Bool) : Prop :=
  ∃ i j,G.graph r (res (2*n)) i ∧ G.graph r (res (2*n+1)) j ∧ (i<j ↔ bit=true)

theorem PrintedFiniteSingleGraph.ReserveOrder.mono {G H : PrintedFiniteSingleGraph S}
    {r : Rank a} {res : ℕ→ℕ} {n : ℕ} {bit : Bool} (h : H.Contains G)
    (hO : G.ReserveOrder r res n bit) : H.ReserveOrder r res n bit := by
  obtain ⟨i,j,h₁,h₂,h₃⟩ := hO
  exact ⟨i,j,h _ _ _ h₁,h _ _ _ h₂,h₃⟩

theorem PrintedFiniteSingleGraph.reserveAdvance (G : PrintedFiniteSingleGraph S)
    (hG : G.GlobalFinite) (r : Rank a) (hr : r.1=0) (res : ℕ→ℕ) (hInject : Injective res)
    (n : ℕ) (bit : Bool) (hg : G.ReserveProgress r res n) :
    ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G ∧
      H.ReserveProgress r res (n+1) ∧ H.ReserveOrder r res n bit := by
  have oldFresh (m : ℕ) (hm : 2*n≤m) : ∀ j,¬G.graph r (res m) j :=
    fun j h=> (not_lt_of_ge hm) ((hg m).mp ⟨j,h⟩)
  have hne : res (2*n)≠res (2*n+1) := fun e=>by have hh := hInject e; omega
  obtain ⟨H,hH,hC,hO,hLast⟩ := G.insert_reserved_pair hG r hr (res (2*n)) (res (2*n+1)) hne
    (oldFresh _ le_rfl) (oldFresh _ (Nat.le_succ _)) bit
  refine ⟨H,hH,hC,?_,hO⟩
  intro m
  constructor
  · rintro ⟨j,hm⟩
    rcases hLast _ _ _ hm with h|⟨_,h|h⟩
    · have hh := (hg m).mp ⟨j,h⟩
      omega
    · have e := hInject h
      omega
    · have e := hInject h
      omega
  · intro h
    by_cases he : m<2*n
    · obtain ⟨j,hj⟩ := (hg m).mpr he
      exact ⟨j,hC _ _ _ hj⟩
    · obtain ⟨i,j,hi,hj,_⟩ := hO
      have eq : m=2*n ∨ m=2*n+1 := by omega
      rcases eq with rfl|rfl
      · exact ⟨i,hi⟩
      · exact ⟨j,hj⟩

theorem PrintedFiniteSingleGraph.reserveProgress_of_extension {G H : PrintedFiniteSingleGraph S}
    (hC : H.Contains G) {r : Rank a} {res : ℕ→ℕ} {n : ℕ} (hG : G.ReserveProgress r res n)
    (hAdd : ∀ m j, H.graph r (res m) j → G.graph r (res m) j ∨ m<2*n) :
    H.ReserveProgress r res n := by
  intro m
  exact ⟨fun ⟨j,h⟩=>(hAdd m j h).elim (fun hg=>(hG m).mp ⟨j,hg⟩) id,
    fun h=>((hG m).mpr h).elim (fun j h=>⟨j,hC _ _ _ h⟩)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.insert_reserved_pair
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_single_cover_target
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.reserveAdvance


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem printedActualCorpus_reserved_payload
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (hr : r.1=0) (m : ℕ) :
    printedRawBase S (printedConcreteMasterCorpus S hc tag E Q T x) r hr
      (printedReservedIndex hc E x r m) = Q.encode m 0 (fun i=>Fin.elim0 i) := by
  let F := actualReserveReadyReindexing S hc E x
  have hF : F.perm r (printedReservedIndex hc E x r m)=Equiv.natSumNatEquivNat (.inl m) :=
    Equiv.apply_symm_apply _ _
  have h := printedRawBase_transport F (printedConcreteMasterCorpus S hc tag E Q T x) r hr _ _ hF
  rw [←h]
  exact printedReserveReadyCorpus_reserved_value S hc tag E Q T r hr (shape_at_base _ hr) x m

set_option maxHeartbeats 1700000 in
theorem printedActualCorpus_reindexing_parameter_injective
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B)
    (r : Rank a) (hr : r.1=0)
    (c : Diagram (printedDiagramSpec S)×PrintedCantor → PrintedCantor) (hInject : Injective c)
    (R : Diagram (printedDiagramSpec S)×PrintedCantor → RawReindexing (printedDiagramSpec S))
    (hOrders : ∀ p n, ((R p).perm r (printedReservedIndex hc E p.1 r (2*n)) <
      (R p).perm r (printedReservedIndex hc E p.1 r (2*n+1))) ↔ c p n=true) :
    Injective (fun p=>(R p).map (printedConcreteMasterCorpus S hc tag E Q T p.1)) := by
  let raw (p : Diagram (printedDiagramSpec S)×PrintedCantor) :=
    printedConcreteMasterCorpus S hc tag E Q T p.1
  let out (p : Diagram (printedDiagramSpec S)×PrintedCantor) := (R p).map (raw p)
  let idx (p : Diagram (printedDiagramSpec S)×PrintedCantor) (m : ℕ) :=
    (R p).perm r (printedReservedIndex hc E p.1 r m)
  have hread p m : printedRawBase S (out p) r hr (idx p m)=Q.encode m 0 (fun i=>Fin.elim0 i) := by
    rw [printedRawBase_transport (R p) (raw p) r hr _ _ rfl]
    exact printedActualCorpus_reserved_payload hc tag E Q T p.1 r hr m
  intro p q he
  change out p=out q at he
  have hGen : out q∈printedGenericDiagrams (printedDiagramSpec S) :=
    (R q).preserves_printedGenericDiagrams (raw q) (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT q.1)
  have hi (m : ℕ) : idx p m=idx q m := by
    apply hGen r
    apply (Equiv.cast (congrArg Shape.Entry (shape_at_base ((printedDiagramSpec S).shape r) hr))).injective
    exact ((congrArg (fun y=>printedRawBase S y r hr (idx p m)) he).symm.trans (hread p m)).trans (hread q m).symm
  apply hInject
  funext n
  have h := hOrders p n
  change (idx p (2*n) < idx p (2*n+1) ↔ _) at h
  rw [hi (2*n),hi (2*n+1)] at h
  have hC : c p n=true ↔ c q n=true := h.symm.trans (hOrders q n)
  cases hp : c p n <;> cases hq : c q n <;> simp_all

def printedAllowedReservedIndex
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (i cut : ℕ) : Prop :=
  ∀ m, i=printedReservedIndex hc E x r m → m<cut

section
variable (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (hT : ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
      ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C))
    (x : Diagram (printedDiagramSpec S))

local notation "Corpus" => printedConcreteMasterCorpus S hc tag E Q
  (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x

def printedSourceRequestedAllowed (base : Rank a) (slot : PrintedRawSlot a) (cut : ℕ) : Prop :=
  slot.1.1≠0 ∨ printedAllowedReservedIndex hc E x base slot.2 cut

def PrintedSingleCertificate.advanceAccepts
    (F : PrintedSingleOpenFamily S) (n : ℕ) (b : Bool) (src tgt : PrintedRawSlot a)
    (G : PrintedFiniteSingleGraph S) (C : PrintedSingleCertificate S) : Prop :=
  C.packet.1.Contains G ∧ Corpus∈C.sourceTest ∧ C.targetTest⊆F.test n ∧
  C.packet.1.Covers tgt ∧
  (printedSourceRequestedAllowed hc E x F.bottom src (2*(n+1)) →
    ∃ j,C.packet.1.graph src.1 src.2 j) ∧
  C.packet.1.ReserveProgress F.bottom (printedReservedIndex hc E x F.bottom) (n+1) ∧
  C.packet.1.ReserveOrder F.bottom (printedReservedIndex hc E x F.bottom) n b

include hA hPool hT in
set_option maxHeartbeats 1500000 in
theorem printedActualCorpus_one_scheduled_transition
    (F : PrintedSingleOpenFamily S)
    (hSupport : (F.payloadRequest hc : PrintedGoodPayloadRequests.{z,u+1}).Supports Q)
    (gap : PrintedWidthTwo (L:=L) a)
    (n : ℕ) (b : Bool) (src tgt : PrintedRawSlot a)
    (G : PrintedFiniteSingleGraph S) (hFin : G.GlobalFinite)
    (hValid : G.ReserveProgress F.bottom (printedReservedIndex hc E x F.bottom) n) :
    ∃ C, PrintedSingleCertificate.advanceAccepts hc tag E Q A x F n b src tgt G C := by
  let r := F.bottom
  let hr := F.zero
  let res := printedReservedIndex hc E x r
  let allowed (p : PrintedRawSlot a) := printedAllowedReservedIndex hc E x r p.2 (2*(n+1))
  let safe (G H : PrintedFiniteSingleGraph S) := ∀ t i j, H.graph t i j → (t.1=0) →
    G.graph t i j ∨ (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read t) Unit x i).2.2≠[]
  have hSafe (G H : PrintedFiniteSingleGraph S) (hc' : H.Contains G) (hSafe' : safe G H)
      (hG : G.ReserveProgress r res (n+1)) : H.ReserveProgress r res (n+1) := by
    apply PrintedFiniteSingleGraph.reserveProgress_of_extension hc' hG
    intro m j h
    refine (hSafe' r _ _ h hr).imp id (fun h=>?_ )
    exact False.elim (((printedReservedIndex_word_nonempty hc E x r hr _).mp h) m rfl)
  obtain ⟨G₁,h1f,h1c,h1v,h1o⟩ := G.reserveAdvance hFin r hr res
    (printedReservedIndex_injective hc E x r) n b hValid
  have hs : ∃ H : PrintedFiniteSingleGraph S, H.GlobalFinite ∧ H.Contains G₁ ∧
      H.ReserveProgress r res (n+1) ∧
      (printedSourceRequestedAllowed hc E x r src (2*(n+1)) → ∃ j,H.graph src.1 src.2 j) := by
    by_cases h : printedSourceRequestedAllowed hc E x r src (2*(n+1))
    · obtain ⟨H,hf,hc',hh,hE⟩ := G₁.cover_source_with_parent h1f src allowed h
      refine ⟨H,hf,hc',PrintedFiniteSingleGraph.reserveProgress_of_extension hc' h1v ?_,fun _=>hh⟩
      intro m j h
      exact (hE r (res m) j h hr).imp id (fun h=>h m rfl)
    · exact ⟨G₁,h1f,fun _ _ _ h=>h,h1v,fun h'=>False.elim (h h')⟩
  obtain ⟨G₂,h2f,h2c,h2v,h2s⟩ := hs
  obtain ⟨G₃,h3f,h3c,h3t,h3safe⟩ := printedActualCorpus_single_cover_target
    hc tag E Q A hA hPool x G₂ h2f tgt
  have h3v := hSafe G₂ G₃ h3c h3safe h2v
  obtain ⟨C,hCc,hCS,hCT,hCsafe⟩ := printedActualCorpus_single_dense_certificate hc tag E Q A hA hPool hT
    x F hSupport gap n G₃ h3f
  refine ⟨C,((h1c.trans h2c).trans h3c).trans hCc,hCS,hCT,hCc.covers h3t,?_,
    hSafe _ _ hCc hCsafe h3v,h1o.mono ((h2c.trans h3c).trans hCc)⟩
  intro h
  obtain ⟨j,hj⟩ := h2s h
  exact ⟨j,(h3c.trans hCc) _ _ _ hj⟩

include hA hPool in
theorem printedActualCorpus_schedule_initial
    (r : Rank a) (hr : r.1=0)
    (V : Set (Diagram (printedDiagramSpec S))) (hV : IsOpen V) (hN : V.Nonempty) :
    ∃ C : PrintedSingleCertificate S, Corpus∈C.sourceTest ∧ C.targetTest⊆V ∧
      C.packet.1.ReserveProgress r (printedReservedIndex hc E x r) 0 := by
  obtain ⟨C,hC,hU,hSafe⟩ := printedActualCorpus_single_first_certificate hc tag E Q A hA hPool x V hV hN
  refine ⟨C,hC,hU,fun m=>?_⟩
  constructor
  · intro h
    obtain ⟨j,hj⟩ := h
    have he := hSafe r _ _ hj hr
    exact False.elim (((printedReservedIndex_word_nonempty hc E x r hr _).mp he) m rfl)
  · intro e
    omega

end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_reindexing_parameter_injective
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_one_scheduled_transition
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_schedule_initial


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem CountableFieldRead.preimage_exact {X : Type s} [TopologicalSpace X] [MeasurableSpace X]
    {K : Set X} {Y : Type v} [Countable Y] {f : X→Y} (h : CountableFieldRead K f)
    (U : Set Y) :
    MeasurableSet {x | f x∈U} ∧ IsClopen {x : K | f x.1∈U} := by
  have hEq : {x | f x∈U} = ⋃ y : U, {x | f x=y.1} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun hx=>⟨⟨f x,hx⟩,rfl⟩,fun ⟨y,hy⟩=>hy.symm ▸ y.2⟩
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact MeasurableSet.iUnion (fun y : U=>h.b y.1)
  · have hope (W : Set Y) : IsOpen {x : K | f x.1∈W} := by
      have e : {x : K | f x.1∈W} = ⋃ y : W,{x : K | f x.1=y.1} := by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion]
        exact ⟨fun hx=>⟨⟨f x.1,hx⟩,rfl⟩,fun ⟨y,hy⟩=>hy.symm ▸ y.2⟩
      rw [e]
      exact isOpen_iUnion fun y=>(h.c y.1).2
    exact ⟨isOpen_compl_iff.mp (hope Uᶜ),hope U⟩

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem printedAllowedReservedIndex_read (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (i cut : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x=>decide (printedAllowedReservedIndex hc E x r i cut)) := by
  let V : Set ℕ := {j | ∀ m,j=Equiv.natSumNatEquivNat (.inl m)→m<cut}
  have he (x : Diagram (printedDiagramSpec S)) :
      printedAllowedReservedIndex hc E x r i cut ↔ (actualReserveReadyReindexing S hc E x).perm r i∈V := by
    unfold printedAllowedReservedIndex V printedReservedIndex
    simp only [mem_ofPred_eq,Equiv.eq_symm_apply]
  have h := (actualReserveReadyReindexing_read S hc E r i).preimage_exact V
  have e : {x | printedAllowedReservedIndex hc E x r i cut} =
      {x | (actualReserveReadyReindexing S hc E x).perm r i∈V} := by
    ext x
    exact he x
  have ec : {x : printedGenericDiagrams (printedDiagramSpec S) | printedAllowedReservedIndex hc E x.1 r i cut} =
      {x : printedGenericDiagrams (printedDiagramSpec S) | (actualReserveReadyReindexing S hc E x.1).perm r i∈V} := by
    ext x
    exact he x.1
  apply CountableFieldRead.decidePred
  · rw [e]; exact h.1
  · rw [ec]; exact h.2

theorem PrintedFiniteSingleGraph.ReserveProgress.read (G : PrintedFiniteSingleGraph S)
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (n : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x=>decide (G.ReserveProgress r (printedReservedIndex hc E x r) n)) := by
  let I := Fin (2*n)
  let J := ↥(G.finite r).toFinset
  let V : Set ℕ := {i | ∃ j,G.graph r i j}
  let tested (x : Diagram (printedDiagramSpec S)) (m : I) := printedReservedIndex hc E x r m.1∈V
  let allowed (x : Diagram (printedDiagramSpec S)) (p : J) :=
    printedAllowedReservedIndex hc E x r p.1.1 (2*n)
  have e (x : Diagram (printedDiagramSpec S)) : G.ReserveProgress r (printedReservedIndex hc E x r) n ↔
      (∀ m, tested x m) ∧ (∀ p,allowed x p) := by
    constructor
    · intro h
      refine ⟨fun m=>(h _).mpr m.2,?_⟩
      intro p m e
      have hp := (G.finite r).mem_toFinset.mp p.2
      change p.1.1=printedReservedIndex hc E x r m at e
      exact (h m).mp ⟨p.1.2,e ▸ hp⟩
    · rintro ⟨hc',hno⟩ m
      exact ⟨fun ⟨j,hj⟩=>hno ⟨(printedReservedIndex hc E x r m,j),(G.finite r).mem_toFinset.mpr hj⟩ _ rfl,
        fun hm=>hc' ⟨m,hm⟩⟩
  have hA (m : I) :=
    (actualReserveReadyReindexing_inverseRead S hc E r (Equiv.natSumNatEquivNat (.inl m.1))).preimage_exact V
  have hB (p : J) := printedAllowedReservedIndex_read hc E r p.1.1 (2*n)
  apply CountableFieldRead.decidePred
  · have he : {x | G.ReserveProgress r (printedReservedIndex hc E x r) n} =
        (⋂ m : I,{x | tested x m}) ∩ ⋂ p : J,{x | decide (allowed x p)=true} := by
      ext x
      simpa only [mem_ofPred_eq,mem_inter_iff,mem_iInter,decide_eq_true_eq] using e x
    rw [he]
    exact (MeasurableSet.iInter fun m=>(hA m).1).inter (MeasurableSet.iInter fun p=>(hB p).b true)
  · let K := printedGenericDiagrams (printedDiagramSpec S)
    have he : {x : K | G.ReserveProgress r (printedReservedIndex hc E x.1 r) n} =
        (⋂ m : I,{x : K | tested x.1 m}) ∩ ⋂ p : J,{x : K | decide (allowed x.1 p)=true} := by
      ext x
      simpa only [mem_ofPred_eq,mem_inter_iff,mem_iInter,decide_eq_true_eq] using e x.1
    rw [he]
    exact (isClopen_iInter_of_finite fun m=>(hA m).2).inter (isClopen_iInter_of_finite fun p=>(hB p).c true)

theorem PrintedFiniteSingleGraph.ReserveOrder.read (G : PrintedFiniteSingleGraph S)
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (n : ℕ) (b : Bool) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x=>decide (G.ReserveOrder r (printedReservedIndex hc E x r) n b)) := by
  let f (p : ℕ×ℕ) := decide (∃ i j,G.graph r p.1 i ∧ G.graph r p.2 j ∧ (i < j ↔ b=true))
  have h₁ := actualReserveReadyReindexing_inverseRead S hc E r (Equiv.natSumNatEquivNat (.inl (2*n)))
  have h₂ := actualReserveReadyReindexing_inverseRead S hc E r (Equiv.natSumNatEquivNat (.inl (2*n+1)))
  exact (h₁.pair h₂).map f

end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.ReserveProgress.read
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.ReserveOrder.read


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

def PrintedRegularTest {X : Type s} [TopologicalSpace X] [MeasurableSpace X]
    (K : Set X) (P : X→Prop) : Prop :=
  MeasurableSet {x | P x} ∧ IsClopen {x : K | P x.1}

namespace PrintedRegularTest
variable {X : Type s} [TopologicalSpace X] [MeasurableSpace X] {K : Set X}
  {P Q : X→Prop}

theorem fixed (K : Set X) (p : Prop) : PrintedRegularTest K (fun _=>p) := by
  by_cases h : p <;> simp [PrintedRegularTest,h,isClopen_univ,isClopen_empty]

theorem conj (hp : PrintedRegularTest K P) (hq : PrintedRegularTest K Q) :
    PrintedRegularTest K (fun x=>P x ∧ Q x) := ⟨hp.1.inter hq.1,hp.2.inter hq.2⟩

theorem impFixed (hp : PrintedRegularTest K P) (q : Prop) :
    PrintedRegularTest K (fun x=>P x → q) := by
  by_cases h : q
  · simpa only [h,implies_true] using fixed K True
  · have eq : (fun x=>P x→q) = fun x=>¬P x := by
      funext x
      exact propext ⟨fun f hp=>h (f hp),fun hp h'=>False.elim (hp h')⟩
    rw [eq]
    exact ⟨hp.1.compl,hp.2.compl⟩

theorem equiv (h : PrintedRegularTest K P) (eq : ∀ x,P x↔Q x) :
    PrintedRegularTest K Q := (funext fun x=>propext (eq x)) ▸ h

theorem from_read (h : CountableFieldRead K (fun x=>decide (P x))) : PrintedRegularTest K P := by
  exact ⟨by simpa only [decide_eq_true_eq] using h.b true,by simpa only [decide_eq_true_eq] using h.c true⟩

theorem pull_fst {Y : Type v} [TopologicalSpace Y] [MeasurableSpace Y]
    (h : PrintedRegularTest K P) :
    PrintedRegularTest {p : X×Y | p.1∈K} (fun p=>P p.1) := by
  let g : {p : X×Y | p.1∈K}→K := fun p=>⟨p.1.1,p.2⟩
  have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  exact ⟨h.1.preimage measurable_fst,h.2.preimage hg⟩

theorem selectBool (B : X→Bool) (hB : Continuous B) (hBM : Measurable B)
    (h : ∀ b : Bool, PrintedRegularTest K (fun x=>if b then Q x else P x)) :
    PrintedRegularTest K (fun x=>if B x then Q x else P x) := by
  have e : {x | if B x then Q x else P x} =
      ({x | B x=true} ∩ {x | Q x}) ∪ ({x | B x=false} ∩ {x | P x}) := by
    ext x
    cases eq : B x <;> simp [eq]
  have ec : {x : K | if B x.1 then Q x.1 else P x.1} =
      ({x : K | B x.1=true} ∩ {x : K | Q x.1}) ∪ ({x : K | B x.1=false} ∩ {x : K | P x.1}) := by
    ext x
    cases eq : B x.1 <;> simp [eq]
  refine ⟨?_,?_⟩
  · rw [e]
    exact ((hBM (measurableSet_singleton true)).inter (h true).1).union
      ((hBM (measurableSet_singleton false)).inter (h false).1)
  · rw [ec]
    let hᵣ (b : Bool) := (isClopen_discrete {b}).preimage (hB.comp (continuous_subtype_val (p:=fun x=>x∈K)))
    exact (((hᵣ true).inter (h true).2).union ((hᵣ false).inter (h false).2))

end PrintedRegularTest

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def PrintedGenericParameterized (S : PrintedSchedule L a) :
    Set (Diagram (printedDiagramSpec S)×PrintedCantor) :=
  {p | p.1∈printedGenericDiagrams (printedDiagramSpec S)}

theorem printedDiagram_hasBorel (D : DiagramSpec a) (hc : Countable (Rank a)) :
    BorelSpace (Diagram D) := by
  let _ : Countable (Rank a) := hc
  let _ (r : Rank a) : BorelSpace (D.shape r).Entry := by cases D.shape r <;> infer_instance
  let _ (r : Rank a) : PolishSpace (D.shape r).Entry := shapeEntryPolish _
  infer_instance

section
variable (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode) (A : List ℕ→Bool)

local notation "Corpus" => printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))

theorem printedConcreteCorpus_measurable : Measurable Corpus :=
  printedMasterCorpus_measurable S hc E Q _ _ (printedDirectCorpusLimitPath_measurable S hc tag E)

theorem printedConcreteCorpus_continuous_on : ContinuousOn Corpus (printedGenericDiagrams (printedDiagramSpec S)) :=
  printedMasterCorpus_continuous_generic S hc E Q _ _ (printedDirectCorpusLimitPath_continuous_generic S hc tag E)

theorem printedConcreteCorpus_compactTests (C : PrintedSingleCertificate S) :
    PrintedRegularTest (printedGenericDiagrams (printedDiagramSpec S)) (fun x=>Corpus x∈C.sourceTest) := by
  let _ := printedDiagram_hasBorel (printedDiagramSpec S) hc
  exact ⟨C.sourceTest_clopen.1.measurableSet.preimage (printedConcreteCorpus_measurable hc tag E Q A),
    C.sourceTest_clopen.preimage (continuousOn_iff_continuous_domRestrict.mp
      (printedConcreteCorpus_continuous_on hc tag E Q A))⟩

theorem printedActualCorpus_transition_regular
    (F : PrintedSingleOpenFamily S) (n : ℕ) (src tgt : PrintedRawSlot a)
    (G : PrintedFiniteSingleGraph S) (C : PrintedSingleCertificate S)
    (c : Diagram (printedDiagramSpec S)×PrintedCantor → PrintedCantor) (hc' : Continuous c)
    (hmeas : Measurable c) :
    PrintedRegularTest (PrintedGenericParameterized S)
      (fun p=>PrintedSingleCertificate.advanceAccepts hc tag E Q A p.1 F n (c p n) src tgt G C) := by
  have ha : PrintedRegularTest (printedGenericDiagrams (printedDiagramSpec S))
      (fun x=>printedSourceRequestedAllowed hc E x F.bottom src (2*(n+1))) := by
    by_cases hr : src.1.1=0
    · have h := PrintedRegularTest.from_read (printedAllowedReservedIndex_read hc E F.bottom src.2 (2*(n+1)))
      exact h.equiv (fun x=>by simp [printedSourceRequestedAllowed,hr])
    · exact (PrintedRegularTest.fixed _ True).equiv (fun x=>by simp [printedSourceRequestedAllowed,hr])
  let B (p : Diagram (printedDiagramSpec S)×PrintedCantor) := c p n
  have hB : Continuous B := (continuous_apply n).comp hc'
  have hBM : Measurable B := (measurable_pi_apply n).comp hmeas
  have hO (b : Bool) := (PrintedRegularTest.from_read
    (PrintedFiniteSingleGraph.ReserveOrder.read C.packet.1 hc E F.bottom n b)).pull_fst (Y:=PrintedCantor)
  have hh := PrintedRegularTest.selectBool (K:=PrintedGenericParameterized S)
    (P:=fun p=>C.packet.1.ReserveOrder F.bottom (printedReservedIndex hc E p.1 F.bottom) n false)
    (Q:=fun p=>C.packet.1.ReserveOrder F.bottom (printedReservedIndex hc E p.1 F.bottom) n true)
    B hB hBM (fun b=>by cases b <;> exact hO _)
  have hOrder : PrintedRegularTest (PrintedGenericParameterized S)
      (fun p=>C.packet.1.ReserveOrder F.bottom (printedReservedIndex hc E p.1 F.bottom) n (c p n)) :=
    hh.equiv (fun p=>by cases e : c p n <;> simp [B,e])
  exact (PrintedRegularTest.fixed _ (C.packet.1.Contains G)).conj
    ((printedConcreteCorpus_compactTests hc tag E Q A C).pull_fst.conj
      ((PrintedRegularTest.fixed _ (C.targetTest⊆F.test n)).conj
        ((PrintedRegularTest.fixed _ (C.packet.1.Covers tgt)).conj
          ((ha.pull_fst.impFixed (∃ j,C.packet.1.graph src.1 src.2 j)).conj
            ((PrintedRegularTest.from_read (PrintedFiniteSingleGraph.ReserveProgress.read C.packet.1 hc E F.bottom (n+1))).pull_fst.conj hOrder)))))

end
end
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_transition_regular


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
set_option maxHeartbeats 5400000 in
theorem printedActualCorpus_parameterized_single_enumeration
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈printedLookupCylinderPartition i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p)
    (hT : ∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
      ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C))
    (F : PrintedSingleOpenFamily S)
    (hSupport : (F.payloadRequest hc : PrintedGoodPayloadRequests.{z,u+1}).Supports Q)
    (gap : PrintedWidthTwo (L:=L) a)
    (V : Set (Diagram (printedDiagramSpec S))) (hV : IsOpen V) (hN : V.Nonempty) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    ∃ R : Diagram D×PrintedCantor→RawReindexing D,
      let H (p : Diagram D×PrintedCantor) := (R p).map (C p.1)
      Measurable H ∧ ContinuousOn H (PrintedGenericParameterized S) ∧ Injective H ∧
      ∀ p,H p∈V ∧ ∀ n,H p∈F.test n := by
  let D := printedDiagramSpec S
  let X := Diagram D×PrintedCantor
  let K := PrintedGenericParameterized S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let r₀ := F.bottom
  let h₀ := F.zero
  let res (p : X) := printedReservedIndex hc E p.1 r₀
  let _ : Countable (Rank a) := hc
  let _ : Countable (PrintedSingleCertificate S) := PrintedSingleCertificate.countable
  let _ : Nonempty (PrintedSingleCertificate S) :=
    ⟨⟨⟨PrintedFiniteSingleGraph.empty,PrintedFiniteSingleGraph.empty_globalFinite⟩,[],by simp⟩⟩
  let _ : Nonempty (PrintedRawSlot a) := ⟨(r₀,0)⟩
  obtain ⟨en,hEn⟩ := exists_surjective_nat (PrintedSingleCertificate S)
  obtain ⟨sl,hSl⟩ := exists_surjective_nat (PrintedRawSlot a)
  obtain ⟨c,hc',hInject⟩ := printedRawDiagramCantorCode D hc
  let _ := printedDiagram_hasBorel D hc
  have hcM : Measurable c := hc'.measurable
  let valid (n : ℕ) (p : X) (i : ℕ) := (en i).packet.1.ReserveProgress r₀ (res p) n
  let I (i : ℕ) : Set X := {p | C p.1∈(en i).sourceTest ∧ (en i).targetTest⊆V ∧ valid 0 p i}
  let P (n i j : ℕ) : Set X := {p | PrintedSingleCertificate.advanceAccepts hc tag E Q A p.1 F n (c p n)
    (sl n) (sl n) (en i).packet.1 (en j)}
  have hIR (i : ℕ) : PrintedRegularTest K (fun p=>p∈I i) :=
    ((printedConcreteCorpus_compactTests hc tag E Q A (en i)).pull_fst.conj
      ((PrintedRegularTest.fixed _ ((en i).targetTest⊆V)).conj
        (PrintedRegularTest.from_read (PrintedFiniteSingleGraph.ReserveProgress.read (en i).packet.1 hc E r₀ 0)).pull_fst))
  have hPR (n i j : ℕ) : PrintedRegularTest K (fun p=>p∈P n i j) :=
    printedActualCorpus_transition_regular hc tag E Q A F n (sl n) (sl n) (en i).packet.1 (en j) c hc' hcM
  have hI (p : X) : ∃ i,p∈I i := by
    obtain ⟨G,hs,ht,hg⟩ := printedActualCorpus_schedule_initial hc tag E Q A hA hPool p.1 r₀ h₀ V hV hN
    obtain ⟨i,rfl⟩ := hEn G
    exact ⟨i,hs,ht,hg⟩
  have hStep (n : ℕ) (p : X) (i : ℕ) (h : valid n p i) : ∃ j,p∈P n i j := by
    obtain ⟨C,hC⟩ := printedActualCorpus_one_scheduled_transition hc tag E Q A hA hPool hT p.1
      F hSupport gap n (c p n) (sl n) (sl n) (en i).packet.1 (en i).packet.2 h
    obtain ⟨j,rfl⟩ := hEn C
    exact ⟨j,hC⟩
  obtain ⟨u,hU,hGood,hInit,hTrans⟩ := printedLeastCertificateTrace K I P valid
    (fun i=>(hIR i).1) (fun i=>(hIR i).2)
    (fun n i j=>(hPR n i j).1) (fun n i j=>(hPR n i j).2) hI
    (fun p i h=>h.2.2) hStep (fun n p i j _ h=>h.2.2.2.2.2.1)
  let G (p : X) (n : ℕ) := (en (u n p)).packet.1
  have hNext (p : X) (n : ℕ) : (G p (n+1)).Contains (G p n) := (hTrans n p).1
  have hMono (p : X) {n m : ℕ} (h : n≤m) : (G p m).Contains (G p n) := by
    induction h with
    | refl => exact fun _ _ _ h=>h
    | @step m h ih => exact ih.trans (hNext p m)
  have hTgt (p : X) (r : Rank a) (j : ℕ) : ∃ n i, (G p n).graph r i j := by
    obtain ⟨n,hn⟩ := hSl (r,j)
    have e : (G p (n+1)).Covers (r,j) := hn ▸ (hTrans n p).2.2.2.1
    obtain ⟨i,hi⟩ := e
    exact ⟨n+1,i,hi⟩
  have hSrc (p : X) (r : Rank a) (i : ℕ) : ∃ n j, (G p n).graph r i j := by
    obtain ⟨n,hn⟩ := hSl (r,i)
    by_cases h : printedSourceRequestedAllowed hc E p.1 r₀ (r,i) (2*(n+1))
    · have hh := (hTrans n p).2.2.2.2.1
      rw [hn] at hh
      obtain ⟨j,hj⟩ := hh h
      exact ⟨n+1,j,hj⟩
    · have hr : r.1=0 := by
        by_contra h'; exact h (Or.inl h')
      have he : r=r₀ := Subtype.ext (hr.trans h₀.symm)
      subst r
      have hh : ¬printedAllowedReservedIndex hc E p.1 r₀ i (2*(n+1)) :=
        fun e=>h (Or.inr e)
      unfold printedAllowedReservedIndex at hh
      push Not at hh
      obtain ⟨m,hm,_⟩ := hh
      obtain ⟨j,hj⟩ := (hGood (m+1) p m).mpr (by omega)
      exact ⟨m+1,j,hm.symm ▸ hj⟩
  let chain (p : X) : RawMatchingChain D := {
    matched n r i j := (G p n).graph r i j
    mono h := hMono p h _ _ _
    completion n := ⟨(G p n).complete,(G p n).complete_matches⟩
    sourceCovered := hSrc p
    targetCovered := hTgt p }
  let R (p : X) := (chain p).finish
  have hM (n : ℕ) (r : Rank a) (i j : ℕ) : MeasurableSet {p : X | (G p n).graph r i j} := by
    let U : Set ℕ := {k | (en k).packet.1.graph r i j}
    exact (hU n).1 ((Set.to_countable U).measurableSet)
  have hC (n : ℕ) (r : Rank a) (i j : ℕ) : IsOpen {p : K | (G p.1 n).graph r i j} := by
    let U : Set ℕ := {k | (en k).packet.1.graph r i j}
    exact (isOpen_discrete U).preimage (continuousOn_iff_continuous_domRestrict.mp (hU n).2)
  refine ⟨R,?_,?_,?_,?_⟩
  · exact RawMatchingChain.family_measurable chain (fun p=>C p.1)
      ((printedConcreteCorpus_measurable hc tag E Q A).comp measurable_fst) hM
  · apply continuousOn_iff_continuous_domRestrict.mpr
    refine RawMatchingChain.family_continuous (fun p : K=>chain p.1) (fun p=>C p.1.1) ?_ hC
    exact (continuousOn_iff_continuous_domRestrict.mp (printedConcreteCorpus_continuous_on hc tag E Q A)).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p=>p.2))
  · apply printedActualCorpus_reindexing_parameter_injective hc tag E Q T hT r₀ h₀ c hInject R
    intro p n
    have h := (hTrans n p).2.2.2.2.2.2
    obtain ⟨i,j,hi,hj,hB⟩ := h
    have hi' := (chain p).finish_matches (n:=n+1) hi
    have hj' := (chain p).finish_matches (n:=n+1) hj
    change (R p).perm r₀ (res p (2*n))=i at hi'
    change (R p).perm r₀ (res p (2*n+1))=j at hj'
    rw [hi',hj']
    exact hB
  · intro p
    let G0 := en (u 0 p)
    refine ⟨(hInit p).2.1 (G0.forces_target (C p.1) (hInit p).1 (R p)
      (fun _ _ _ h=>(chain p).finish_matches (n:=0) h)),?_⟩
    intro n
    let Gb := en (u (n+1) p)
    exact (hTrans n p).2.2.1 (Gb.forces_target (C p.1) (hTrans n p).2.1 (R p)
      (fun _ _ _ h=>(chain p).finish_matches (n:=n+1) h))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_parameterized_single_enumeration

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

set_option maxHeartbeats 1500000 in
/-- Build the one concrete corpus and its parameterized single-copy
reindexing using a shared bottom code for both sets of tests. The
same corpus and lookup remain explicit for the later pair proof. -/
theorem printedActualCorpus_joint_parameterized_prefix_copy
    (hc : Countable (Rank a)) (single : PrintedSingleOpenFamily S) (pair : PrintedPairOpenFamily.{u,v} S)
    (gap : PrintedWidthTwo (L:=L) a)
    (V : Set (Diagram (printedDiagramSpec S))) (hV : IsOpen V) (hN : V.Nonempty) :
    let D := printedDiagramSpec S
    let W : PrintedGoodPayloadRequests.{max (u+1) v,u+1} := single.payloadRequest hc
    ∃ (tag : Rank a↪ℕ) (E : PrintedAlphabetEnumerators D)
        (Q : PrintedBottomWordCode) (A : List ℕ→Bool)
        (R : Diagram D×PrintedCantor→RawReindexing D),
      let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
      let C := printedConcreteMasterCorpus S hc tag E Q T
      let H (p : Diagram D×PrintedCantor) := (R p).map (C p.1)
      (∀ p m n w, m∈printedLookupCylinderPartition p → Q.encode m n w∈printedLookupPool p) ∧
      W.Supports Q ∧ (pair.payloadRequest hc).Supports Q ∧
      (∀ i p k, PrintedTrialLegal p → ∃ n∈printedLookupCylinderPartition i, k≤n ∧
        ∀ t∈p, A (printedTrialEval n t.1)=t.2) ∧
      (∀ r ℓ (B C : PrintedRestrictionCode), B≠C →
        ∃ n, A (printedLookupKey tag r (n::ℓ) B)≠A (printedLookupKey tag r (n::ℓ) C)) ∧
      Measurable H ∧ ContinuousOn H (PrintedGenericParameterized S) ∧ Injective H ∧
      (∀ p,H p∈V ∩ printedGenericDiagrams D ∧ ∀ n,H p∈single.test n) ∧
      ∀ j p q,Prefix D j (H p) (H q) ↔ Prefix D j p.1 q.1 := by
  let D := printedDiagramSpec S
  obtain ⟨tag,E,Q,A,hPool,hSupport,hPair,hA,hT⟩ := printedActualCorpus_joint_inputs hc single pair
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨R,hM,hC,hI,hV'⟩ := printedActualCorpus_parameterized_single_enumeration
    hc tag E Q A hA hPool hT single hSupport gap V hV hN
  let H (p : Diagram D×PrintedCantor) := (R p).map (C p.1)
  refine ⟨tag,E,Q,A,R,hPool,hSupport,hPair,hA,hT,hM,hC,hI,?_,?_⟩
  · intro p
    exact ⟨⟨(hV' p).1,(R p).preserves_printedGenericDiagrams (C p.1)
      (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT p.1)⟩,(hV' p).2⟩
  · intro j p q
    let e := prefixEquivalence L hc D j
    have hp := (R p).prefixRelated (C p.1) j
    have hq := (R q).prefixRelated (C q.1) j
    exact (show Prefix D j (H p) (H q) ↔ Prefix D j (C p.1) (C q.1) from
      ⟨fun h=>e.trans hp (e.trans h (e.symm hq)),fun h=>e.trans (e.symm hp) (e.trans h hq)⟩).trans
      (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT j p.1 q.1)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_joint_parameterized_prefix_copy
