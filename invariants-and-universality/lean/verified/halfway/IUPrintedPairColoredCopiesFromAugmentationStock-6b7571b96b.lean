import IUPrintedPairColorBankStock
import IUPrintedPairedCorpusPrescribedReadbackStock

universe u v w z
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology MeasureTheory
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000

/-- The precisely isolated physical input still needed by the pair
color theorem: normalize the marker-augmented raw inputs, retain
the prescribed original pair type, and expose the very same
normalized physical rows to the stock finite matcher. -/
structure PrintedPairPhysicalAugmentation {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (ty : Rank a→ActualDiagram M→ActualDiagram M→PrintedPairColorType) where
  map : ActualDiagram M→ActualDiagram M
  measurable_map : Measurable map
  continuousOn_map : ContinuousOn map (printedGenericDiagrams (printedDiagramSpec M.schedule))
  injective_map : Injective map
  mapsTo_generic : MapsTo map (printedGenericDiagrams (printedDiagramSpec M.schedule))
    (printedGenericDiagrams (printedDiagramSpec M.schedule))
  preserves_prefix : ∀ t≤a,∀ x y,
    ActualPrefix M t (map x) (map y) ↔ ActualPrefix M t x y
  normalized_type : ∀ (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec M.schedule)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool),
    (∀ r l (B B' : PrintedRestrictionCode), B≠B'→∃ n,T r (n::l) B≠T r (n::l) B') →
    ∀ (k : Rank a) (x y : ActualDiagram M), ActualPrefix M k.1 x y →
    ¬ rosterEq (printedDiagramSpec M.schedule) x y k →
    ∃ (P : PairWindowSpec) (F : Bool→RawReindexing (printedDiagramSpec M.schedule)),
      (P = (ty k x y).canonicalWindow (k.1+1<a) ∨
        P = ((ty k x y).canonicalWindow (k.1+1<a)).reverseSides) ∧
      PrintedConcretePairReadback M.schedule hc tag E Q T k (map x) (map y) P F

theorem PrintedPairPhysicalAugmentation.keeps_first_difference {a : Ordinal.{u}}
    {M : InstantiatedPrintedIntervalTheorem a} {hc : Countable (Rank a)}
    {ty : Rank a→ActualDiagram M→ActualDiagram M→PrintedPairColorType}
    (F : PrintedPairPhysicalAugmentation M hc ty) (k : Rank a)
    {x y : ActualDiagram M} (hPre : ActualPrefix M k.1 x y)
    (hSplit : ¬rosterEq (printedDiagramSpec M.schedule) x y k) :
    ActualPrefix M k.1 (F.map x) (F.map y) ∧
      ¬rosterEq (printedDiagramSpec M.schedule) (F.map x) (F.map y) k := by
  have hp := (F.preserves_prefix k.1 k.2.le x y).mpr hPre
  refine ⟨hp,fun hBad=>?_⟩
  have hNext : k.1+1≤a := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt k.2
  have hFull : ActualPrefix M (k.1+1) (F.map x) (F.map y) := by
    intro r hr
    by_cases he : r=k
    · exact he.symm ▸ hBad
    · exact hp r (lt_of_le_of_ne (le_of_lt_succ (by simpa only [Order.succ_eq_add_one] using hr))
        (fun h => he (Subtype.ext h)))
  exact hSplit ((F.preserves_prefix (k.1+1) hNext x y).mp hFull k (lt_add_one _))

/-- Simultaneously satisfies the original kernel cuts, the prescribed
nonmeager range, and every countable Borel pair-color test, once the
literal marker augmentation is provided. The same generic corpus
and the same actual copy serve both conclusions. -/
theorem printedPairColoredCopies_from_physical_augmentation {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a)) (ha : 0<a)
    (ty : Rank a→ActualDiagram M→ActualDiagram M→PrintedPairColorType)
    (Aug : PrintedPairPhysicalAugmentation M hc ty)
    {I : Type v} [Countable I] {J : Type w} [Countable J]
    {Y : J→Type z} [∀ j,MeasurableSpace (Y j)] [∀ j,StandardBorelSpace (Y j)]
    (K : I→ActualDiagram M→ActualDiagram M→Prop) (hE : ∀ i,Equivalence (K i))
    (hExt : ∀ i {x y},ActualPrefix M a x y→K i x y)
    (hB : ∀ i (X : Type (u+1)) [TopologicalSpace X] [PolishSpace X]
      (l r : X→ActualDiagram M), Continuous l→Continuous r→
      BaireMeasurableSet {d | K i (l d) (r d)})
    (V : Set (ActualDiagram M)) (hV : BaireMeasurableSet V) (hNV : Vᶜ∉residual _)
    (c : ∀ l : J,PrintedInequivalentPair (printedDiagramSpec M.schedule)→Y l)
    (mc : ∀ l,Measurable (c l))
    (hInv : ∀ l (p q : PrintedInequivalentPair (printedDiagramSpec M.schedule)),
      ActualPrefix M a p.1.1 q.1.1 → ActualPrefix M a p.1.2 q.1.2 → c l p=c l q)
    (hSymm : ∀ l (p q : PrintedInequivalentPair (printedDiagramSpec M.schedule)),
      p.1.1=q.1.2 → p.1.2=q.1.1 → c l p=c l q) :
    ∃ (j : I→Ordinal.{u}) (q : ∀ l,Rank a→PrintedPairColorType→Y l)
      (H : ActualDiagram M×PrintedCantor→ActualDiagram M),
      (∀ i,j i≤a ∧ PrintedGenericCut (printedDiagramSpec M.schedule) (K i) (j i) ∧
        ∀ t<j i,¬PrintedGenericCut (printedDiagramSpec M.schedule) (K i) t) ∧
      Measurable H ∧ ContinuousOn H {p | p.1∈printedGenericDiagrams (printedDiagramSpec M.schedule)} ∧
      Injective H ∧ (∀ p,H p∈V∩printedGenericDiagrams (printedDiagramSpec M.schedule)) ∧
      (∀ t≤a,∀ p p',ActualPrefix M t (H p) (H p')↔ActualPrefix M t p.1 p'.1) ∧
      (∀ i p p',K i (H p) (H p')↔ActualPrefix M (j i) p.1 p'.1) ∧
      ∀ l k p p',ActualPrefix M k.1 p.1 p'.1 →
        ¬rosterEq (printedDiagramSpec M.schedule) p.1 p'.1 k →
        ∀ he : ¬ActualPrefix M a (H p) (H p'),
          c l ⟨(H p,H p'),he⟩=q l k (ty k p.1 p'.1) := by
  let _ : Countable (Rank a) := hc
  let S := M.schedule
  let D := printedDiagramSpec S
  let _ : PolishSpace (Diagram D) := diagramPolish D
  let gap := printedWidthTwo_of_ladder_spacing M.spacing
  let eP (t : Ordinal.{u}) := prefixEquivalence M.L hc D t
  let Qcopy (p : Diagram D×PrintedCantor) := (Aug.map p.1,p.2)
  choose j hBound hCut hLeast using fun i=>printedGenericCut_exists_least D (K i) (hExt i)
  obtain ⟨O,hNO,hO,G,hG,_,hSub,hImp⟩ := printedGenericCut_openPatch D K j hCut V hV hNV
  obtain ⟨singleTest,sOpen,sDense,sSub⟩ := denseOpenTestsBelowResidual hG
  let single : PrintedSingleOpenFamily S := ⟨⟨0,ha⟩,rfl,singleTest,sOpen,sDense⟩
  let OK (i : I) (k : Rank a) (P : PairWindowSpec) : Set (P.ExactPairChart S k) :=
    if k.1<j i then {d | ¬K i (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)}
    else univ
  have hOK (i : I) (k : Rank a) (P : PairWindowSpec) : OK i k P∈residual _ := by
    by_cases hk : k.1<j i
    · simp only [OK,ite_eq_left hk]
      exact P.exactChart_disagreement_from_actual_amalgams hc S gap k
        (fun _=>CommonMiddleWindow.reindexesAllResidualTests_actualMaster gap)
        (K i) (hE i) (hExt i) (hLeast i _ hk) (hB i)
    · simp [OK,hk]
  have hh (i : I) (k : Rank a) (P : PairWindowSpec) :=
    let _ := P.exactPairChart_polish S k
    denseOpenTestsBelowResidual (hOK i k P)
  choose test tOpen tDense tSub using hh
  obtain ⟨q,Tc,hColor⟩ := printedOrdinalPairTests_for_inequivalent_colors M hc ha c mc hInv hSymm
  let tests : PrintedOrdinalPairTests S (I⊕J) := {

    test idx k P n := match idx with
      | .inl i => test i k P n
      | .inr l => Tc.test l k P n
    testOpen idx k P n := by cases idx with
      | inl i => exact tOpen i k P n
      | inr l => exact Tc.testOpen l k P n
    testDense idx k P n := by cases idx with
      | inl i => exact tDense i k P n
      | inr l => exact Tc.testDense l k P n }
  obtain ⟨tag,alphabet,Q,B,R,hPool,hQ,hLookup,hTrace,hM,hC,hI,hRange,hPrefix⟩ :=
    printedCorpusPreparationForMain_ready S hc single tests gap O hO hNO
  let T := fun r ℓ w=>B (printedLookupKey tag r ℓ w)
  let C := printedConcreteMasterCorpus S hc tag alphabet Q T
  let H₀ (p : Diagram D×PrintedCantor) := (R p).map (C p.1)
  let H := H₀ ∘ Qcopy
  have hIn (p : Diagram D×PrintedCantor) : H p∈G := sSub _ (hRange (Qcopy p)).2
  have hHP (t : Ordinal.{u}) (ht : t≤a) (p p' : Diagram D×PrintedCantor) :
      Prefix D t (H p) (H p') ↔ Prefix D t p.1 p'.1 :=
    (hPrefix t (Qcopy p) (Qcopy p')).trans (Aug.preserves_prefix t ht p.1 p'.1)
  have mH : Measurable H := hM.comp ((Aug.measurable_map.comp measurable_fst).prodMk measurable_snd)
  have cQ : ContinuousOn Qcopy {p | p.1∈printedGenericDiagrams D} :=
    (Aug.continuousOn_map.comp continuous_fst.continuousOn (fun _ h=>h)).prodMk continuous_snd.continuousOn
  have cH : ContinuousOn H {p | p.1∈printedGenericDiagrams D} :=
    hC.comp cQ (fun _ h=>Aug.mapsTo_generic h)
  have iQ : Injective Qcopy := by
    intro p p' he
    have right : (Qcopy p).2=(Qcopy p').2 := congrArg Prod.snd he
    exact Prod.ext (Aug.injective_map (congrArg Prod.fst he)) right
  have leftReturn (p p' : Diagram D×PrintedCantor) (k : Rank a)
      (P : PairWindowSpec) (F : Bool→RawReindexing D)
      (d : P.ExactPairChart S k) (N : Bool→RawReindexing D)
      (hRead : ∀ b,P.exactChartDiagram S k b d=(N b).map ((F b).map (if b then C (Aug.map p'.1) else C (Aug.map p.1)))) :
      Prefix D a (H p) (P.exactChartDiagram S k false d) ∧
        Prefix D a (H p') (P.exactChartDiagram S k true d) := by
    constructor
    · rw [hRead false]
      exact (eP a).trans ((eP a).symm ((R (Qcopy p)).prefixRelated (C (Aug.map p.1)) a))
        ((eP a).trans ((F false).prefixRelated _ a) ((N false).prefixRelated _ a))
    · rw [hRead true]
      exact (eP a).trans ((eP a).symm ((R (Qcopy p')).prefixRelated (C (Aug.map p'.1)) a))
        ((eP a).trans ((F true).prefixRelated _ a) ((N true).prefixRelated _ a))
  refine ⟨j,q,H,fun i=>⟨hBound i,hCut i,hLeast i⟩,mH,cH,hI.comp iQ,
    fun p=>hSub ⟨(hRange (Qcopy p)).1.1,hIn p⟩,hHP,?_,?_⟩
  · intro i p p'
    constructor
    · intro e
      by_contra hfail
      obtain ⟨k,hk,hPre,hSplit⟩ := printedLeastFailedComparisonRank D (j i) p.1 p'.1 hfail
      obtain ⟨haPre,haSplit⟩ := Aug.keeps_first_difference k hPre hSplit
      obtain ⟨P,F,d,N,_,_,hd,hRead⟩ := printedPairedCorpusMatching_of_widthTwo S hc gap
        tests tag alphabet Q B hPool hQ hLookup hTrace (.inl i) k (Aug.map p.1) (Aug.map p'.1) haPre haSplit
      have hb := tSub i k P d hd
      simp only [OK,ite_eq_left hk,mem_ofPred_eq] at hb
      obtain ⟨hl,hr⟩ := leftReturn p p' k P F d N hRead
      exact hb ((hE i).trans ((hE i).symm (hExt i hl)) ((hE i).trans e (hExt i hr)))
    · intro e
      exact hImp i (H p) (hIn p) (H p') (hIn p') ((hHP _ (hBound i) _ _).mpr e)
  · intro l k p p' hPre hSplit he
    obtain ⟨haPre,_haSplit⟩ := Aug.keeps_first_difference k hPre hSplit
    obtain ⟨P,F,hType,NR⟩ := Aug.normalized_type tag alphabet Q T hTrace k p.1 p'.1 hPre hSplit
    obtain ⟨d,N,hd,hRead⟩ := printedPairedCorpus_matching_from_readback S hc gap
      tests tag alphabet Q B hPool hQ hLookup hTrace (.inr l) k (Aug.map p.1) (Aug.map p'.1) haPre P F NR
    obtain ⟨hl,hr⟩ := leftReturn p p' k P F d N hRead
    have he' : ¬Prefix D a (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d) :=
      fun hh=>he ((eP a).trans hl ((eP a).trans hh ((eP a).symm hr)))
    exact (hInv l ⟨(H p,H p'),he⟩ ⟨_,he'⟩ hl hr).trans
      (hColor l k P d (ty k p.1 p'.1) hType hd he')

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairColoredCopies_from_physical_augmentation
