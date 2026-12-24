import IUPrintedCorpusSemanticInputContinuityStock
import IUPrintedTheorem411Stock

universe u v w z

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem printedAllowedReservedIndex_read_semInput (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (i cut : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x=>decide (printedAllowedReservedIndex hc E x r i cut)) := by
  let V : Set ℕ := {j | ∀ m,j=Equiv.natSumNatEquivNat (.inl m)→m<cut}
  have he (x : Diagram (printedDiagramSpec S)) :
      printedAllowedReservedIndex hc E x r i cut ↔ (actualReserveReadyReindexing S hc E x).perm r i∈V := by
    unfold printedAllowedReservedIndex V printedReservedIndex
    simp only [mem_ofPred_eq,Equiv.eq_symm_apply]
  have h := (actualReserveReadyReindexing_read_semInput S hc E r i).preimage_exact V
  have e : {x | printedAllowedReservedIndex hc E x r i cut} =
      {x | (actualReserveReadyReindexing S hc E x).perm r i∈V} := by
    ext x
    exact he x
  have ec : {x : printedSemanticInputDiagrams (printedDiagramSpec S) | printedAllowedReservedIndex hc E x.1 r i cut} =
      {x : printedSemanticInputDiagrams (printedDiagramSpec S) | (actualReserveReadyReindexing S hc E x.1).perm r i∈V} := by
    ext x
    exact he x.1
  apply CountableFieldRead.decidePred
  · rw [e]; exact h.1
  · rw [ec]; exact h.2

theorem PrintedFiniteSingleGraph.ReserveProgress.read_semInput (G : PrintedFiniteSingleGraph S)
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (n : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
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
    (actualReserveReadyReindexing_inverseRead_semInput S hc E r (Equiv.natSumNatEquivNat (.inl m.1))).preimage_exact V
  have hB (p : J) := printedAllowedReservedIndex_read_semInput hc E r p.1.1 (2*n)
  apply CountableFieldRead.decidePred
  · have he : {x | G.ReserveProgress r (printedReservedIndex hc E x r) n} =
        (⋂ m : I,{x | tested x m}) ∩ ⋂ p : J,{x | decide (allowed x p)=true} := by
      ext x
      simpa only [mem_ofPred_eq,mem_inter_iff,mem_iInter,decide_eq_true_eq] using e x
    rw [he]
    exact (MeasurableSet.iInter fun m=>(hA m).1).inter (MeasurableSet.iInter fun p=>(hB p).b true)
  · let K := printedSemanticInputDiagrams (printedDiagramSpec S)
    have he : {x : K | G.ReserveProgress r (printedReservedIndex hc E x.1 r) n} =
        (⋂ m : I,{x : K | tested x.1 m}) ∩ ⋂ p : J,{x : K | decide (allowed x.1 p)=true} := by
      ext x
      simpa only [mem_ofPred_eq,mem_inter_iff,mem_iInter,decide_eq_true_eq] using e x.1
    rw [he]
    exact (isClopen_iInter_of_finite fun m=>(hA m).2).inter (isClopen_iInter_of_finite fun p=>(hB p).c true)

theorem PrintedFiniteSingleGraph.ReserveOrder.read_semInput (G : PrintedFiniteSingleGraph S)
    (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (n : ℕ) (b : Bool) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x=>decide (G.ReserveOrder r (printedReservedIndex hc E x r) n b)) := by
  let f (p : ℕ×ℕ) := decide (∃ i j,G.graph r p.1 i ∧ G.graph r p.2 j ∧ (i < j ↔ b=true))
  have h₁ := actualReserveReadyReindexing_inverseRead_semInput S hc E r (Equiv.natSumNatEquivNat (.inl (2*n)))
  have h₂ := actualReserveReadyReindexing_inverseRead_semInput S hc E r (Equiv.natSumNatEquivNat (.inl (2*n+1)))
  exact (h₁.pair h₂).map f

end
section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def PrintedSemanticParameterized (S : PrintedSchedule L a) :
    Set (Diagram (printedDiagramSpec S)×PrintedCantor) :=
  {p | p.1∈printedSemanticInputDiagrams (printedDiagramSpec S)}

section
variable (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode) (A : List ℕ→Bool)

local notation "Corpus" => printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))

theorem printedConcreteCorpus_continuous_on_semInput : ContinuousOn Corpus (printedSemanticInputDiagrams (printedDiagramSpec S)) :=
  printedMasterCorpus_continuous_generic_semInput S hc E Q _ _ (printedDirectCorpusLimitPath_continuous_generic_semInput S hc tag E)

theorem printedConcreteCorpus_compactTests_semInput (C : PrintedSingleCertificate S) :
    PrintedRegularTest (printedSemanticInputDiagrams (printedDiagramSpec S)) (fun x=>Corpus x∈C.sourceTest) := by
  let _ := printedDiagram_hasBorel (printedDiagramSpec S) hc
  exact ⟨C.sourceTest_clopen.1.measurableSet.preimage (printedConcreteCorpus_measurable hc tag E Q A),
    C.sourceTest_clopen.preimage (continuousOn_iff_continuous_domRestrict.mp
      (printedConcreteCorpus_continuous_on_semInput hc tag E Q A))⟩

theorem printedActualCorpus_transition_regular_semInput
    (F : PrintedSingleOpenFamily S) (n : ℕ) (src tgt : PrintedRawSlot a)
    (G : PrintedFiniteSingleGraph S) (C : PrintedSingleCertificate S)
    (c : Diagram (printedDiagramSpec S)×PrintedCantor → PrintedCantor) (hc' : Continuous c)
    (hmeas : Measurable c) :
    PrintedRegularTest (PrintedSemanticParameterized S)
      (fun p=>PrintedSingleCertificate.advanceAccepts hc tag E Q A p.1 F n (c p n) src tgt G C) := by
  have ha : PrintedRegularTest (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x=>printedSourceRequestedAllowed hc E x F.bottom src (2*(n+1))) := by
    by_cases hr : src.1.1=0
    · have h := PrintedRegularTest.from_read (printedAllowedReservedIndex_read_semInput hc E F.bottom src.2 (2*(n+1)))
      exact h.equiv (fun x=>by simp [printedSourceRequestedAllowed,hr])
    · exact (PrintedRegularTest.fixed _ True).equiv (fun x=>by simp [printedSourceRequestedAllowed,hr])
  let B (p : Diagram (printedDiagramSpec S)×PrintedCantor) := c p n
  have hB : Continuous B := (continuous_apply n).comp hc'
  have hBM : Measurable B := (measurable_pi_apply n).comp hmeas
  have hO (b : Bool) := (PrintedRegularTest.from_read
    (PrintedFiniteSingleGraph.ReserveOrder.read_semInput C.packet.1 hc E F.bottom n b)).pull_fst (Y:=PrintedCantor)
  have hh := PrintedRegularTest.selectBool (K:=PrintedSemanticParameterized S)
    (P:=fun p=>C.packet.1.ReserveOrder F.bottom (printedReservedIndex hc E p.1 F.bottom) n false)
    (Q:=fun p=>C.packet.1.ReserveOrder F.bottom (printedReservedIndex hc E p.1 F.bottom) n true)
    B hB hBM (fun b=>by cases b <;> exact hO _)
  have hOrder : PrintedRegularTest (PrintedSemanticParameterized S)
      (fun p=>C.packet.1.ReserveOrder F.bottom (printedReservedIndex hc E p.1 F.bottom) n (c p n)) :=
    hh.equiv (fun p=>by cases e : c p n <;> simp [B,e])
  exact (PrintedRegularTest.fixed _ (C.packet.1.Contains G)).conj
    ((printedConcreteCorpus_compactTests_semInput hc tag E Q A C).pull_fst.conj
      ((PrintedRegularTest.fixed _ (C.targetTest⊆F.test n)).conj
        ((PrintedRegularTest.fixed _ (C.packet.1.Covers tgt)).conj
          ((ha.pull_fst.impFixed (∃ j,C.packet.1.graph src.1 src.2 j)).conj
            ((PrintedRegularTest.from_read (PrintedFiniteSingleGraph.ReserveProgress.read_semInput C.packet.1 hc E F.bottom (n+1))).pull_fst.conj hOrder)))))

end
end
section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
set_option maxHeartbeats 5400000 in
theorem printedActualCorpus_parameterized_single_enumeration_semInput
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
      Measurable H ∧ ContinuousOn H (PrintedSemanticParameterized S) ∧ Injective H ∧
      ∀ p,H p∈V ∧ ∀ n,H p∈F.test n := by
  let D := printedDiagramSpec S
  let X := Diagram D×PrintedCantor
  let K := PrintedSemanticParameterized S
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
    ((printedConcreteCorpus_compactTests_semInput hc tag E Q A (en i)).pull_fst.conj
      ((PrintedRegularTest.fixed _ ((en i).targetTest⊆V)).conj
        (PrintedRegularTest.from_read (PrintedFiniteSingleGraph.ReserveProgress.read_semInput (en i).packet.1 hc E r₀ 0)).pull_fst))
  have hPR (n i j : ℕ) : PrintedRegularTest K (fun p=>p∈P n i j) :=
    printedActualCorpus_transition_regular_semInput hc tag E Q A F n (sl n) (sl n) (en i).packet.1 (en j) c hc' hcM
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
    exact (continuousOn_iff_continuous_domRestrict.mp (printedConcreteCorpus_continuous_on_semInput hc tag E Q A)).comp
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

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

set_option maxHeartbeats 1500000 in
/-- Build the one concrete corpus and its parameterized single-copy
reindexing using a shared bottom code for both sets of tests. The
same corpus and lookup remain explicit for the later pair proof. -/
theorem printedActualCorpus_joint_parameterized_prefix_copy_semInput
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
      Measurable H ∧ ContinuousOn H (PrintedSemanticParameterized S) ∧ Injective H ∧
      (∀ p,H p∈V ∩ printedGenericDiagrams D ∧ ∀ n,H p∈single.test n) ∧
      ∀ j p q,Prefix D j (H p) (H q) ↔ Prefix D j p.1 q.1 := by
  let D := printedDiagramSpec S
  obtain ⟨tag,E,Q,A,hPool,hSupport,hPair,hA,hT⟩ := printedActualCorpus_joint_inputs hc single pair
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨R,hM,hC,hI,hV'⟩ := printedActualCorpus_parameterized_single_enumeration_semInput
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


def PrintedSemanticCorpusPreparationForMain {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] : Prop :=
  ∀ (single : PrintedSingleOpenFamily S) (pair : PrintedOrdinalPairTests S I)
    (_gap : PrintedWidthTwo (L:=L) a)
    (O : Set (Diagram (printedDiagramSpec S))), IsOpen O→O.Nonempty→
    let D := printedDiagramSpec S
    ∃ (tag : Rank a↪ℕ) (alphabet : PrintedAlphabetEnumerators D)
        (Q : PrintedBottomWordCode) (B : List ℕ→Bool)
        (R : Diagram D×PrintedCantor→RawReindexing D),
      let C := printedConcreteMasterCorpus S hc tag alphabet Q (fun r ℓ w=>B (printedLookupKey tag r ℓ w))
      let H (p : Diagram D×PrintedCantor) := (R p).map (C p.1)
      (∀ p m n w,m∈printedLookupCylinderPartition p→Q.encode m n w∈printedLookupPool p) ∧
      ((pair.asFamily).payloadRequest hc).Supports Q ∧
      (∀ i p k,PrintedTrialLegal p→∃ n∈printedLookupCylinderPartition i,k≤n ∧
        ∀ t∈p,B (printedTrialEval n t.1)=t.2) ∧
      (∀ r ℓ (w w' : PrintedRestrictionCode),w≠w'→
        ∃ n,B (printedLookupKey tag r (n::ℓ) w)≠B (printedLookupKey tag r (n::ℓ) w')) ∧
      Measurable H ∧ ContinuousOn H {p | p.1∈printedSemanticInputDiagrams D} ∧ Injective H ∧
      (∀ p,H p∈O ∩ printedGenericDiagrams D ∧ ∀ n,H p∈single.test n) ∧
      ∀ j p q,Prefix D j (H p) (H q)↔Prefix D j p.1 q.1

theorem printedSemanticCorpusPreparationForMain_ready {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] : PrintedSemanticCorpusPreparationForMain S hc (I:=I) := by
  intro single pair gap O hO hNO
  obtain ⟨tag,A,Q,B,R,hPool,_hSingle,hPair,hB,hT,hM,hC,hI,hRange,hPre⟩ :=
    printedActualCorpus_joint_parameterized_prefix_copy_semInput hc single pair.asFamily gap O hO hNO
  exact ⟨tag,A,Q,B,R,hPool,hPair,hB,hT,hM,hC,hI,hRange,hPre⟩


end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_parameterized_single_enumeration_semInput
#print axioms InvariantsUniversality.Chapter4.Interval.printedSemanticCorpusPreparationForMain_ready
