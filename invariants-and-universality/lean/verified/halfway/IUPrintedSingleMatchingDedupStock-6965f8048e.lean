
import IUPrintedJointParameterizedPrefixCopyDedupStock
import IUPrintedPairedMatchingTopologyStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

/-- The literal ordinary finite extension rule on an arbitrary enumerated
single source. Parent, bottom cylinder, limit prefix, lower and upper
incidences are demanded in one trial. Finite avoidance expresses infinitely
many choices; an absent adjacent rank imposes no score. -/
def PrintedSingleVertexExtension (x : Diagram (printedDiagramSpec S)) : Prop :=
  ∀ (r : Rank a) (parent : ℕ) (O : Set PrintedCantor), IsOpen O → O.Nonempty →
    ∀ (old : List ℕ)
      (lower : ∀ q : Rank a,q.1+1=r.1 → List (ℕ×Bool))
      (upper : ∀ t : Rank a,r.1+1=t.1 → List (ℕ×Bool)),
      (∀ q h, ((lower q h).map Prod.fst).Nodup) →
      (∀ t h, ((upper t h).map Prod.fst).Nodup) →
      ∀ F : Finset ℕ, ∃ i∉F,
        printedHasParent (D:=printedDiagramSpec S) (scheduleNode S r).parent parent i ∧
        (∀ hr : r.1=0,printedRawBase S x r hr i∈O) ∧
        (∀ (hr : IsSuccLimit r.1) (n : ℕ) (hn : n<old.length),printedRawPath S x r hr i n=old[n]'hn) ∧
        (∀ (q : Rank a) (h : q.1+1=r.1) (p : ℕ×Bool),p∈lower q h →
          printedRawBit S x q r h i p.1=p.2) ∧
        (∀ (t : Rank a) (h : r.1+1=t.1) (p : ℕ×Bool),p∈upper t h →
          printedRawBit S x r t h p.1 i=p.2)

theorem PrintedSingleVertexExtension.donor
    {x : Diagram (printedDiagramSpec S)} (hx : PrintedSingleVertexExtension x)
    (y : Diagram (printedDiagramSpec S)) (G : PrintedFiniteSingleGraph S)
    (r : Rank a) (j parent : ℕ) (O : Set PrintedCantor) (hO : IsOpen O ∧ O.Nonempty) (old : List ℕ) :
    ∃ i∉G.freshSource r ∅,
      printedHasParent (D:=printedDiagramSpec S) (scheduleNode S r).parent parent i ∧
      (∀ hr : r.1=0,printedRawBase S x r hr i∈O) ∧
      (∀ (hr : IsSuccLimit r.1) (n : ℕ) (hn : n<old.length),printedRawPath S x r hr i n=old[n]'hn) ∧
      (∀ (q : Rank a) (h : q.1+1=r.1) (l m : ℕ), G.graph q l m →
        printedRawBit S x q r h i l=printedRawBit S y q r h j m) ∧
      (∀ (t : Rank a) (h : r.1+1=t.1) (l m : ℕ), G.graph t l m →
        printedRawBit S x r t h l i=printedRawBit S y r t h m j) := by
  let lower (q : Rank a) (h : q.1+1=r.1) := G.slotPorts q (fun m=>printedRawBit S y q r h j m)
  let upper (t : Rank a) (h : r.1+1=t.1) := G.slotPorts t (fun m=>printedRawBit S y r t h m j)
  obtain ⟨i,hi,hP,hB,hPath,hL,hU⟩ := hx r parent O hO.1 hO.2 old lower upper
    (fun q h=>G.slotPorts_nodup q (fun m=>printedRawBit S y q r h j m))
    (fun t h=>G.slotPorts_nodup t (fun m=>printedRawBit S y r t h m j))
    (G.freshSource r ∅)
  refine ⟨i,hi,hP,hB,hPath,?_,?_⟩
  · intro q h l m hm
    exact hL q h _ (G.slotPorts_witness q _ hm)
  · intro t h l m hm
    exact hU t h _ (G.slotPorts_witness t _ hm)

theorem PrintedSingleVertexExtension.ready_step
    {x : Diagram (printedDiagramSpec S)} (hx : PrintedSingleVertexExtension x)
    (y : Diagram (printedDiagramSpec S)) (O : PrintedRawSlot a→Set PrintedCantor)
    (depth : PrintedRawSlot a→ℕ)
    (G : PrintedFiniteSingleGraph S) (hG : G.ReadsAgree x y O depth)
    (hO : ∀ p,IsOpen (O p) ∧ (O p).Nonempty)
    (p : PrintedRawSlot a)
    (hReady : ∀ q∈printedDataPrereqs S y depth p,G.Covers q.1)
    (hFresh : ¬G.Covers p) :
    ∃ H : PrintedFiniteSingleGraph S,H.Contains G ∧ H.ReadsAgree x y O depth ∧ H.Covers p ∧
      (G.GlobalFinite→H.GlobalFinite) := by
  rcases p with ⟨r,j⟩
  let parent := printedMatchedParent G r j
  have hRung (hr : IsSuccLimit r.1) : ∃ old : List ℕ, old.length=depth (r,j) ∧
      ∀ (u : ℕ→ℕ), (∀ (n : ℕ) (hn : n<old.length),u n=old[n]'hn) →
        ∀ n<depth (r,j), G.graph (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) u)
          (prefixRead n (S.words r n) (printedRawPath S y r hr j)) := by
    refine G.limit_old_prefix y r hr j _ ?_
    exact fun n hn=>hReady _ (printedDataPrereqs_rung S y depth (r,j) hr n hn)
  let old := if h : IsSuccLimit r.1 then (hRung h).choose else []
  obtain ⟨i,hi,hPar,hBase,hPath,hLo,hUp⟩ := hx.donor y G r j parent (O (r,j)) (hO (r,j)) old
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
  refine ⟨H,fun _ _ _ h=>Or.inl h,⟨?_,G.insertPair_bits x y hG.2.1 r i j hs ht hp hLo hUp,?_⟩,
    ⟨i,Or.inr ⟨rfl,rfl,rfl⟩⟩,G.insertPair_globalFinite r i j hs ht hp⟩
  · intro t l m h hr
    rcases h with h|⟨e₁,e₂,e₃⟩
    · exact hG.1 t l m h hr
    · subst t
      subst l
      subst m
      exact hBase hr
  · intro t l m h hr n hn
    rcases h with h|⟨e₁,e₂,e₃⟩
    · exact Or.inl (hG.2.2 t l m h hr n hn)
    · subst t
      subst l
      subst m
      apply Or.inl
      have hh : old=(hRung hr).choose := dite_eq_left hr
      have hE := (hRung hr).choose_spec.2
      rw [←hh] at hE
      exact hE _ (hPath hr) n hn

theorem PrintedSingleVertexExtension.finite_targets
    {x : Diagram (printedDiagramSpec S)} (hx : PrintedSingleVertexExtension x)
    (y : Diagram (printedDiagramSpec S)) (O : PrintedRawSlot a→Set PrintedCantor)
    (depth : PrintedRawSlot a→ℕ) (requested : Finset (PrintedRawSlot a))
    (hO : ∀ p,IsOpen (O p) ∧ (O p).Nonempty)
    (G : PrintedFiniteSingleGraph S) (hG : G.ReadsAgree x y O depth) :
    ∃ H : PrintedFiniteSingleGraph S,H.Contains G ∧ H.ReadsAgree x y O depth ∧
      (∀ p∈printedRawRequestsClosed (printedDataPrereqs S y depth) requested,H.Covers p) ∧
      (G.GlobalFinite→H.GlobalFinite) := by
  let Deps := printedDataPrereqs S y depth
  let D := printedRawRequestsClosed Deps requested
  let missing (G : PrintedFiniteSingleGraph S) := D.filter (fun p=>¬G.Covers p)
  have hDone := fun (p : PrintedRawSlot a) (hp : p∈D)
    (q : {q : PrintedRawSlot a // q.1.1<p.1.1}) (hq : q∈Deps p)=>
      printedRawRequestsClosed_closes Deps hp hq
  have build (n : ℕ) : ∀ G : PrintedFiniteSingleGraph S,(missing G).card=n → G.ReadsAgree x y O depth →
      ∃ H : PrintedFiniteSingleGraph S,H.Contains G ∧ H.ReadsAgree x y O depth ∧
        (∀ p∈D,H.Covers p) ∧ (G.GlobalFinite→H.GlobalFinite) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G hN hG'
      by_cases ho : ∀ p∈D,G.Covers p
      · exact ⟨G,fun _ _ _ h=>h,hG',ho,id⟩
      obtain ⟨p,hP,hF,hReady⟩ := printedRawRequests_next Deps D hDone G.Covers ho
      obtain ⟨K,hKG,hGood,hC,hGlobal⟩ := hx.ready_step y O depth G hG' hO p hReady hF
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
      obtain ⟨H,hHK,hH,hHD,hF'⟩ := ih _ hlt K rfl hGood
      exact ⟨H,hKG.trans hHK,hH,hHD,fun h=>hF' (hGlobal h)⟩
  exact build _ G rfl hG

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleVertexExtension.donor
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleVertexExtension.ready_step
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleVertexExtension.finite_targets

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

/-- The finite old-payload test is indexed by two finite ordered lists of
distinct slots. There is no restriction to a distinguished coding corpus. -/
def PrintedSingleOpenFamily.SectionsFor (F : PrintedSingleOpenFamily S)
    (x : Diagram (printedDiagramSpec S)) : Prop :=
  ∀ (n m : ℕ) (e f : Fin m↪ℕ),
    Dense {q | (printedSingleBottomPayloadSplit S F.bottom F.zero e).symm
      (fun i=>printedRawBase S x F.bottom F.zero (f i),q)∈F.test n}

theorem PrintedSingleOpenFamily.test_in_actual_bottom_section (F : PrintedSingleOpenFamily S)
    (G : PrintedFiniteSingleGraph S) (x : Diagram (printedDiagramSpec S))
    (sections : F.SectionsFor x) (n : ℕ)
    (V : Set (Diagram (printedDiagramSpec S))) (hV : IsOpen V) (hx : G.complete.map x∈V) :
    ∃ y∈F.test n ∩ V,∀ r i j,G.graph r i j → ∀ hr : r.1=0,
      printedRawBase S y r hr j=printedRawBase S (G.complete.map x) r hr j := by
  let b := F.bottom
  let db := F.zero
  let z := G.complete.map x
  let U := (G.finite b).toFinset.image Prod.snd
  let em := (Fintype.equivFin (↥U)).symm
  let e : Fin (Fintype.card (↥U))↪ℕ := em.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let f := e.trans (G.complete.perm b).symm.toEmbedding
  let M := printedSingleBottomPayloadSplit S b db e
  let w0 := (M z).1
  let y0 := (M z).2
  have hRange (i : ℕ) (hi : i∈U) : ∃ k,e k=i := by
    exact ⟨em.symm ⟨i,hi⟩,congrArg Subtype.val (em.apply_symm_apply _)⟩
  have hw (k) : w0 k=printedRawBase S x b db (f k) :=
    (printedSingleBottomPayloadSplit_reads b db e z k).trans
      (printedRawBase_transport G.complete x b db _ _ (Equiv.apply_symm_apply _ _))
  have hD : Dense {y | M.symm (w0,y)∈F.test n} := by
    rw [funext hw]
    exact sections n _ e f
  let H := {y | M.symm (w0,y)∈V}
  have hH : IsOpen H := hV.preimage (M.continuous_symm.comp (continuous_const.prodMk continuous_id))
  have hY : y0∈H := by
    change M.symm ((M z).1,(M z).2)∈V
    simpa only [Prod.eta,M.symm_apply_apply] using hx
  obtain ⟨tail,hf,hF⟩ := hD.inter_open_nonempty H hH ⟨y0,hY⟩
  let y := M.symm (w0,tail)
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

structure PrintedSingleMatchingHypotheses (F : PrintedSingleOpenFamily S)
    (x : Diagram (printedDiagramSpec S)) : Prop where
  extension : PrintedSingleVertexExtension x
  bottomDistinct : Injective (printedRawBase S x F.bottom F.zero)
  pathDistinct : ∀ (r : Rank a) (hr : IsSuccLimit r.1),Injective (printedRawPath S x r hr)
  sections : F.SectionsFor x

/-- Actual finite-stage density for every arbitrary enumerated single
source satisfying the printed finite extension and payload hypotheses. -/
theorem PrintedSingleMatchingHypotheses.dense_certificate
    {F : PrintedSingleOpenFamily S} {x : Diagram (printedDiagramSpec S)}
    (H : PrintedSingleMatchingHypotheses F x)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (n : ℕ) (G : PrintedFiniteSingleGraph S) (hG : G.GlobalFinite) :
    ∃ C : PrintedSingleCertificate S,C.packet.1.Contains G ∧ x∈C.sourceTest ∧ C.targetTest⊆F.test n := by
  obtain ⟨N,G₀,h00,h0f,_,_,hRef⟩ := G.freeze_before_refining hG hc gap F.bottom x H.pathDistinct
  let V := G.frozenTest G₀ N (G.complete.map x)
  have hV : IsOpen V := (G.frozenTest_isClopen G₀ N _ hG h0f).2
  obtain ⟨y,⟨hy,hV'⟩,hBase⟩ := F.test_in_actual_bottom_section G x H.sections n V hV (G.mem_frozenTest G₀ N _)
  obtain ⟨B,eB,hTest⟩ := printedRawFiniteCylinder_refine y (F.hOpen n) hy
  have hBottom' := hBase
  have hBits := hV'.1
  have hPaths := hV'.2
  rw [←eB] at hBottom' hBits hPaths
  obtain ⟨K,hKG,hKf,hKr,_⟩ := hRef B hBottom' hBits hPaths
  obtain ⟨J,hJK,hJ,hAll,hFin⟩ := H.extension.finite_targets
    B.center B.baseOpen B.depth B.requestedSlots B.baseOpen_open K hKr
  obtain ⟨C,eC,hC,hU⟩ := B.compile_certificate J (hFin hKf) x hJ
    (fun p hp=>hAll p (printedRawRequestsClosed_contains _ hp))
  exact ⟨C,eC.symm ▸ (h00.trans hKG).trans hJK,hC,hU.trans hTest⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleOpenFamily.test_in_actual_bottom_section
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleMatchingHypotheses.dense_certificate

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

theorem PrintedFiniteSingleGraph.coverBoth (G : PrintedFiniteSingleGraph S) (hG : G.GlobalFinite)
    (src tgt : PrintedRawSlot a) :
    ∃ H : PrintedFiniteSingleGraph S,H.Contains G ∧ H.GlobalFinite ∧
      (∃ j,H.graph src.1 src.2 j) ∧ H.Covers tgt := by
  let i := (G.complete.perm tgt.1).symm tgt.2
  let deps := printedRawSlotPrereqs S (fun _=>∅)
  let U := printedRawRequestsClosed deps {src,(tgt.1,i)}
  have hA (r : Rank a) (j : ℕ) (hj : (r,j)∈U) (p : ParentSpec r)
      (hp : (scheduleNode S r).parent=some p) : (p.rank.1,p.parent j)∈U :=
    printedRawRequestsClosed_closes deps hj
      (printedRawSlotPrereqs_parent S _ _ _ (by simp [printedRawSlotParent,hp]))
  let H := G.extendOnSources U hA
  have hS : src∈U := printedRawRequestsClosed_contains _ (by simp)
  have hI : (tgt.1,i)∈U := printedRawRequestsClosed_contains _ (by simp)
  exact ⟨H,fun _ _ _ h=>Or.inl h,G.extendOnSources_globalFinite hG U hA,
    ⟨G.complete.perm src.1 src.2,Or.inr ⟨hS,rfl⟩⟩,⟨i,Or.inr ⟨hI,Equiv.apply_symm_apply _ _⟩⟩⟩

/-- Arbitrary-source Borel least-certificate search, with source and target
coverage scheduled at each stage. No corpus reserve is assumed here. -/
theorem printedSingleMatching_borel_raw {X : Type v} [MeasurableSpace X]
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (F : PrintedSingleOpenFamily S)
    (x : X→Diagram (printedDiagramSpec S)) (hx : Measurable x)
    (H : ∀ p,PrintedSingleMatchingHypotheses F (x p))
    (G₀ : PrintedFiniteSingleGraph S) (hG₀ : G₀.GlobalFinite)
    (V : Set (Diagram (printedDiagramSpec S))) (hV : (⋂ n,F.test n)⊆V) :
    ∃ R : X→RawReindexing (printedDiagramSpec S),
      (∀ r i,Measurable fun p=>(R p).perm r i) ∧
      (∀ r j,Measurable fun p=>((R p).perm r).symm j) ∧
      Measurable (fun p=>(R p).map (x p)) ∧
      (∀ p r i j,G₀.graph r i j→(R p).perm r i=j) ∧
      ∀ p,(R p).map (x p)∈V := by
  let _ : TopologicalSpace X := ⊥
  let _ : Countable (Rank a) := hc
  let _ : Countable (PrintedSingleCertificate S) := PrintedSingleCertificate.countable
  let _ : Nonempty (PrintedSingleCertificate S) := ⟨⟨⟨G₀,hG₀⟩,[],by simp⟩⟩
  let _ : Nonempty (PrintedRawSlot a) := ⟨(F.bottom,0)⟩
  let _ := printedDiagram_hasBorel (printedDiagramSpec S) hc
  obtain ⟨en,hEn⟩ := exists_surjective_nat (PrintedSingleCertificate S)
  obtain ⟨sl,hSl⟩ := exists_surjective_nat (PrintedRawSlot a)
  let I (i : ℕ) : Set X := { _p : X | (en i).packet.1.Contains G₀ }
  let P (n i j : ℕ) : Set X := {p |
    (en j).packet.1.Contains (en i).packet.1 ∧ x p∈(en j).sourceTest ∧
      (en j).targetTest⊆F.test n ∧ (en j).packet.1.Covers (sl n) ∧
      (∃ z,(en j).packet.1.graph (sl n).1 (sl n).2 z)}
  have hI : ∀ p : X,∃ i,p∈I i := by
    intro p
    obtain ⟨i,hi⟩ := hEn ⟨⟨G₀,hG₀⟩,[],by simp⟩
    exact ⟨i,by change (en i).packet.1.Contains G₀; rw [hi]; exact fun _ _ _ h=>h⟩
  have hP (n i : ℕ) (p : X) : ∃ j,p∈P n i j := by
    obtain ⟨J,hJI,hJ,hSrc,hTgt⟩ := (en i).packet.1.coverBoth (en i).packet.2 (sl n) (sl n)
    obtain ⟨C,hCJ,hRead,hTar⟩ := (H p).dense_certificate hc gap n J hJ
    obtain ⟨j,rfl⟩ := hEn C
    obtain ⟨t,ht⟩ := hSrc
    exact ⟨j,hJI.trans hCJ,hRead,hTar,hCJ.covers hTgt,⟨t,hCJ _ _ _ ht⟩⟩
  have hIM (i : ℕ) : MeasurableSet (I i) := by
    by_cases hi : (en i).packet.1.Contains G₀
    · have he : I i=univ := Set.ext fun _=>by simp [I,hi]
      rw [he]
      exact MeasurableSet.univ
    · have he : I i=∅ := Set.ext fun _=>by simp [I,hi]
      rw [he]
      exact MeasurableSet.empty
  have hPM (n i j : ℕ) : MeasurableSet (P n i j) := by
    let q := (en j).packet.1.Contains (en i).packet.1 ∧ (en j).targetTest⊆F.test n ∧
      (en j).packet.1.Covers (sl n) ∧ (∃ z,(en j).packet.1.graph (sl n).1 (sl n).2 z)
    by_cases hq : q
    · have hEq : P n i j=x ⁻¹' (en j).sourceTest := by
        ext p
        exact ⟨fun h=>h.2.1,fun hp=>⟨hq.1,hp,hq.2⟩⟩
      rw [hEq]
      exact ((en j).sourceTest_clopen.1.measurableSet).preimage hx
    · have hEq : P n i j=∅ := by
        ext p
        exact ⟨fun h=>False.elim (hq ⟨h.1,h.2.2⟩),fun h=>False.elim h⟩
      rw [hEq]
      exact MeasurableSet.empty
  have hClopen (U : Set X) : IsClopen (Subtype.val ⁻¹' U : Set (∅ : Set X)) := by
    have he : (Subtype.val ⁻¹' U : Set (∅ : Set X))=∅ := Set.ext fun p=>False.elim p.2
    rw [he]
    exact isClopen_empty
  obtain ⟨u,hu,_,hInit,hTrans⟩ := printedLeastCertificateTrace (∅ : Set X) I P (fun _ _ _=>True)
    hIM (fun i=>hClopen (I i)) hPM (fun n i j=>hClopen (P n i j)) hI
    (fun _ _ _=>trivial) (fun n p i _=>hP n i p) (fun _ _ _ _ _ _=>trivial)
  let G (p : X) (n : ℕ) := (en (u n p)).packet.1
  have hNext (p : X) (n : ℕ) : (G p (n+1)).Contains (G p n) := (hTrans n p).1
  have hMono (p : X) {n m : ℕ} (h : n≤m) : (G p m).Contains (G p n) := by
    induction h with
    | refl => exact fun _ _ _ h=>h
    | @step m h ih => exact ih.trans (hNext p m)
  have hTgt (p : X) (r : Rank a) (j : ℕ) : ∃ n i,(G p n).graph r i j := by
    obtain ⟨n,hn⟩ := hSl (r,j)
    have e : (G p (n+1)).Covers (r,j) := hn ▸ (hTrans n p).2.2.2.1
    obtain ⟨i,hi⟩ := e
    exact ⟨n+1,i,hi⟩
  have hSrc (p : X) (r : Rank a) (i : ℕ) : ∃ n j,(G p n).graph r i j := by
    obtain ⟨n,hn⟩ := hSl (r,i)
    have e := (hTrans n p).2.2.2.2
    rw [hn] at e
    obtain ⟨j,hj⟩ := e
    exact ⟨n+1,j,hj⟩
  let chain (p : X) : RawMatchingChain (printedDiagramSpec S) := {
    matched n r i j := (G p n).graph r i j
    mono h := hMono p h _ _ _
    completion n := ⟨(G p n).complete,(G p n).complete_matches⟩
    sourceCovered := hSrc p
    targetCovered := hTgt p }
  let R (p : X) := (chain p).finish
  have hM (n : ℕ) (r : Rank a) (i j : ℕ) : MeasurableSet {p : X | (G p n).graph r i j} := by
    let W : Set ℕ := {k | (en k).packet.1.graph r i j}
    exact (hu n).1 ((Set.to_countable W).measurableSet)
  refine ⟨R,?_,?_,RawMatchingChain.family_measurable chain x hx hM,?_,?_⟩
  · intro r i
    apply measurable_to_countable'
    intro j
    have he : {p | (R p).perm r i=j}=⋃ n,{p | (G p n).graph r i j} := by
      ext p
      simp only [mem_ofPred_eq,mem_iUnion]
      exact (chain p).finish_perm_iff r i j
    change MeasurableSet {p | (R p).perm r i=j}
    rw [he]
    exact MeasurableSet.iUnion (fun n=>hM n r i j)
  · intro r j
    apply measurable_to_countable'
    intro i
    have he : {p | ((R p).perm r).symm j=i}=⋃ n,{p | (G p n).graph r i j} := by
      ext p
      simp only [mem_ofPred_eq,mem_iUnion]
      exact (chain p).finish_symm_iff r i j
    change MeasurableSet {p | ((R p).perm r).symm j=i}
    rw [he]
    exact MeasurableSet.iUnion (fun n=>hM n r i j)
  · intro p r i j h
    exact (chain p).finish_matches (n:=0) ((hInit p) _ _ _ h)
  · intro p
    apply hV
    exact mem_iInter.mpr (fun n=>(hTrans n p).2.2.1
      ((en (u (n+1) p)).forces_target (x p) (hTrans n p).2.1 (R p)
        (fun _ _ _ h=>(chain p).finish_matches (n:=n+1) h)))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSingleMatching_borel_raw

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology MeasureTheory
open InvariantsUniversality.PolishPermutation InvariantsUniversality.SmoothDiagramAction
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

/-- Exactly the pointwise Polish space of permutations on free rosters
and the coherent rooted automorphisms on the actual address trees. -/
abbrev PrintedSingleMatchingCarrier (S : PrintedSchedule L a) :=
  parentSubgroup (printedDiagramSpec S)

def RawReindexing.singlePolish (f : RawReindexing (printedDiagramSpec S)) : PrintedSingleMatchingCarrier S :=
  ⟨f.perm,f.parent⟩

theorem RawReindexing.singlePolish_read (f : RawReindexing (printedDiagramSpec S)) :
    subgroupReindexing S f.singlePolish=f :=
  RawReindexing.eq_of_equal_perms _ _ rfl

def printedSingleMotionEquiv (S : PrintedSchedule L a) :
    RawReindexing (printedDiagramSpec S) ≃ PrintedSingleMatchingCarrier S where
  toFun := RawReindexing.singlePolish
  invFun := subgroupReindexing S
  left_inv := RawReindexing.singlePolish_read
  right_inv _ := Subtype.ext rfl

theorem printedSingleMatching_coord (r : Rank a) (i : ℕ) :
    Continuous (fun f : PrintedSingleMatchingCarrier S=>f.val r i) :=
  (continuous_perm_apply i).comp ((continuous_apply r).comp continuous_subtype_val)

theorem printedSingleMatching_inverseCoord (r : Rank a) (i : ℕ) :
    Continuous (fun f : PrintedSingleMatchingCarrier S=>(f.val r).symm i) :=
  (continuous_perm_symm_apply i).comp ((continuous_apply r).comp continuous_subtype_val)

theorem printedSingleMatching_continuous_map (x : Diagram (printedDiagramSpec S)) :
    Continuous (fun f : PrintedSingleMatchingCarrier S=>(subgroupReindexing S f).map x) :=
  RawReindexing.variable_map_continuous (subgroupReindexing S)
    printedSingleMatching_coord printedSingleMatching_inverseCoord _ continuous_const

theorem printedSingleMatching_open_forward
    (f : PrintedSingleMatchingCarrier S) (O : Set (PrintedSingleMatchingCarrier S))
    (hO : IsOpen O) (hf : f∈O) :
    ∃ Q : Finset (PrintedRawSlot a),∀ g : PrintedSingleMatchingCarrier S,
      (∀ q∈Q,g.val q.1 q.2=f.val q.1 q.2) → g∈O := by
  obtain ⟨V,hV,rfl⟩ := IsInducing.subtypeVal.isOpen_iff.1 hO
  obtain ⟨I,U,hI,hIU⟩ := isOpen_pi_iff.1 hV f.val hf
  have aux (r : Rank a) : ∃ (n : ℕ) (w : Fin n→ℕ),
      f.val r∈tupleCylinder w ∧ (r∈I → tupleCylinder w⊆U r) := by
    by_cases hr : r∈I
    · obtain ⟨_,⟨n,w,rfl⟩,hv,hs⟩ := tupleCylinder_basis.exists_subset_of_mem_open (hI r hr).2 (hI r hr).1
      exact ⟨n,w,hv,fun _=>hs⟩
    · exact ⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun h=>False.elim (hr h)⟩
  choose n w hw hs using aux
  let Q := I.biUnion (fun r=>(Finset.univ : Finset (Fin (n r))).image (fun i=>(r,w r i)))
  refine ⟨Q,fun g hg=>hIU ?_⟩
  intro r hr
  apply hs r hr
  intro i
  have hm : (r,w r i)∈Q :=
    Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  exact (hg _ hm).trans (hw r i)

theorem printedSinglePacket_of_motion (f : RawReindexing (printedDiagramSpec S))
    (Q : Finset (PrintedRawSlot a)) :
    ∃ G : PrintedFiniteSingleGraph S,G.GlobalFinite ∧
      ∀ q∈Q,G.graph q.1 q.2 (f.perm q.1 q.2) := by
  let deps := printedRawSlotPrereqs S (fun _=>∅)
  let U := printedRawRequestsClosed deps Q
  have hAnc (r : Rank a) (j : ℕ) (hj : (r,j)∈U) (p : ParentSpec r)
      (hp : (scheduleNode S r).parent=some p) : (p.rank.1,p.parent j)∈U :=
    printedRawRequestsClosed_closes deps hj
      (printedRawSlotPrereqs_parent S _ _ _ (by simp [printedRawSlotParent,hp]))
  let G : PrintedFiniteSingleGraph S := {
    graph r i j := (r,i)∈U ∧ f.perm r i=j
    finite r := by
      let map (i : ℕ) := (i,f.perm r i)
      refine ((U.finite_toSet.image Prod.snd).image map).subset ?_
      rintro ⟨i,j⟩ ⟨h,e⟩
      exact ⟨i,⟨(r,i),h,rfl⟩,Prod.ext rfl e⟩
    leftUnique _ _ _ _ h h' := h.2.symm.trans h'.2
    rightUnique r _ _ _ h h' := (f.perm r).injective (h.2.trans h'.2.symm)
    ancestor r i j h p hp := by
      have hc : parentSpec ((printedDiagramSpec S).shape r)=some p :=
        ((printedDiagramAddressData S).nodeParent r).trans hp
      exact ⟨hAnc _ _ h.1 p hp,by rw [←h.2,f.parent r p hc]⟩ }
  let c (q : PrintedRawSlot a) := (q.1,q.2,f.perm q.1 q.2)
  refine ⟨G,(U.finite_toSet.image c).subset ?_,fun q hq=>⟨printedRawRequestsClosed_contains _ hq,rfl⟩⟩
  rintro ⟨r,i,j⟩ ⟨h,e⟩
  exact ⟨(r,i),h,Prod.ext rfl (Prod.ext rfl e)⟩

theorem PrintedSingleMatchingHypotheses.denseGdelta
    {F : PrintedSingleOpenFamily S} {x : Diagram (printedDiagramSpec S)}
    (H : PrintedSingleMatchingHypotheses F x)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (V : Set (Diagram (printedDiagramSpec S))) (hV : (⋂ n,F.test n)⊆V) :
    ∃ G : Set (PrintedSingleMatchingCarrier S),Dense G ∧ IsGδ G ∧
      ∀ f∈G,(subgroupReindexing S f).map x∈V := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (PrintedSingleMatchingCarrier S) := parentSubgroup_polish (printedDiagramSpec S)
  let E (f : PrintedSingleMatchingCarrier S) := (subgroupReindexing S f).map x
  let G (n : ℕ) := E ⁻¹' F.test n
  have hOpen (n : ℕ) : IsOpen (G n) := (F.hOpen n).preimage (printedSingleMatching_continuous_map x)
  have hDense (n : ℕ) : Dense (G n) := by
    rw [dense_iff_inter_open]
    intro O hO hNE
    obtain ⟨f,hf⟩ := hNE
    obtain ⟨Q,hQ⟩ := printedSingleMatching_open_forward f O hO hf
    obtain ⟨B,hB,hRead⟩ := printedSinglePacket_of_motion (subgroupReindexing S f) Q
    obtain ⟨C,hCB,hSrc,hU⟩ := H.dense_certificate hc gap n B hB
    let g := C.packet.1.complete.singlePolish
    have hg : g∈O := by
      apply hQ
      intro q hq
      exact C.packet.1.complete_matches _ _ _ (hCB _ _ _ (hRead q hq))
    refine ⟨g,hg,?_⟩
    change (subgroupReindexing S g).map x∈F.test n
    rw [show subgroupReindexing S g=C.packet.1.complete from C.packet.1.complete.singlePolish_read]
    exact hU (C.forces_target x hSrc _ C.packet.1.complete_matches)
  refine ⟨⋂ n,G n,dense_iInter_of_isOpen hOpen hDense,IsGδ.iInter_of_isOpen hOpen,?_⟩
  intro f hf
  exact hV (mem_iInter.mpr fun n=>mem_iInter.mp hf n)

theorem printedSingleMatching_measurable_toPolish {X : Type v} [MeasurableSpace X]
    (hc : Countable (Rank a))
    (R : X→RawReindexing (printedDiagramSpec S))
    (hFor : ∀ r i,Measurable (fun p=>(R p).perm r i))
    (hBack : ∀ r i,Measurable (fun p=>((R p).perm r).symm i)) :
    @Measurable X (PrintedSingleMatchingCarrier S) _ (borel _) (fun p=>(R p).singlePolish) := by
  let _ : Countable (Rank a) := hc
  let Y := PrintedSingleMatchingCarrier S
  let _ : PolishSpace Y := parentSubgroup_polish (printedDiagramSpec S)
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let I := Bool×Rank a×ℕ
  let _ : Countable I := inferInstanceAs (Countable (Bool×Rank a×ℕ))
  let _ : BorelSpace (I→ℕ) := Pi.borelSpace
  let code (f : Y) (q : I) := if q.1 then (f.val q.2.1).symm q.2.2 else f.val q.2.1 q.2.2
  have hC : Continuous code := by
    apply continuous_pi
    rintro ⟨b,r,i⟩
    cases b
    · exact printedSingleMatching_coord r i
    · exact printedSingleMatching_inverseCoord r i
  have hI : Injective code := by
    intro f g h
    apply Subtype.ext
    funext r
    exact Equiv.ext fun i=>congrFun h (false,r,i)
  apply (hC.measurableEmbedding hI).measurable_comp_iff.1
  apply measurable_pi_iff.mpr
  rintro ⟨b,r,i⟩
  cases b
  · exact hFor r i
  · exact hBack r i

theorem printedSingleMatching_borel {X : Type v} [MeasurableSpace X]
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (F : PrintedSingleOpenFamily S)
    (x : X→Diagram (printedDiagramSpec S)) (hx : Measurable x)
    (H : ∀ p,PrintedSingleMatchingHypotheses F (x p))
    (G₀ : PrintedFiniteSingleGraph S) (hG₀ : G₀.GlobalFinite)
    (V : Set (Diagram (printedDiagramSpec S))) (hV : (⋂ n,F.test n)⊆V) :
    ∃ M : X→PrintedSingleMatchingCarrier S,
      @Measurable X (PrintedSingleMatchingCarrier S) _ (borel _) M ∧
      Measurable (fun p=>(subgroupReindexing S (M p)).map (x p)) ∧
      (∀ p r i j,G₀.graph r i j→(M p).val r i=j) ∧
      ∀ p,(subgroupReindexing S (M p)).map (x p)∈V := by
  obtain ⟨R,hFor,hBack,hMap,hHold,hHit⟩ := printedSingleMatching_borel_raw hc gap F x hx H G₀ hG₀ V hV
  let M := fun p=>(R p).singlePolish
  have hr (p : X) : subgroupReindexing S (M p)=R p := (R p).singlePolish_read
  exact ⟨M,printedSingleMatching_measurable_toPolish hc R hFor hBack,
    (show (fun p=>(subgroupReindexing S (M p)).map (x p))=(fun p=>(R p).map (x p)) by simp only [hr]) ▸ hMap,
    hHold,fun p=>by rw [hr]; exact hHit p⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedSingleMatchingHypotheses.denseGdelta
#print axioms InvariantsUniversality.Chapter4.Interval.printedSingleMatching_borel
