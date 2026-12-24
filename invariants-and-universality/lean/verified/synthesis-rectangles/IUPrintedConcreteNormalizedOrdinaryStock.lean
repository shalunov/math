import IUPrintedConcretePairPortTransportStock
import IUPrintedChronologicalVertexDispatchFused
import IUPrintedActualMasterOrdinaryScoreFamilyStock
import IUPrintedCorpusPairedCommonSuccessorStock
import IUPrintedCorpusOrdinaryUpperShapesStock
universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000

theorem printedConcrete_parent_before_immediatePredecessor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (r t : Rank a) (ht : r.1+1=t.1) (hlt : r.1<t.1)
    (p : Option (ParentSpec t)) (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ ht p)
    (q : ParentSpec t) (hq : p=some q) : q.rank.1.1<r.1 := by
  have hp : parentSpec ((printedDiagramSpec S).shape t)=some q := by rw [hs,hq]; rfl
  rw [(printedDiagramAddressData S).nodeParent t] at hp
  exact printedParent_below_window S gap r t (windowFirst_le_second r t ht.symm) q hp

/-- When the whole predecessor is still shared, equality of the complete
symbolic upper keys implies equality of the physical corpus vertices
(including the old actual address parent). The upper rank itself may
be precisely the first differing rank. -/
theorem printedConcretePaired_upperKey_vertexEq {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a)
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r ℓ (R S : PrintedRestrictionCode), R≠S → ∃ n,T r (n::ℓ) R≠T r (n::ℓ) S)
    (r t : Rank a) (ht : r.1+1=t.1) (hlt : r.1<t.1)
    (p : Option (ParentSpec t)) (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ ht p)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) t.1 x y)
    (i j : ℕ)
    (hK : printedSharedClassKeyLeft S hc E t r ht hlt p hs x y i=
      printedSharedClassKeyRight S hc E t r ht hlt p hs x y j) :
    let C := printedConcreteMasterCorpus S hc tag E Q T
    vertexEq (printedDiagramSpec S) (C x) (C y) t i j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have hPrior := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT t.1 x y).mpr hP
  have hRead (s : Rank a) (h : s.1<t.1) :=
    (printedCorpusRankInterface_of_trials S hc tag E Q T hT s x y (fun q hq=>hP q (hq.trans h))).readback
  have hF : PrintedLiteralFieldsCorrespond D x y
        (printedLiteralSuccessorFields_at S hc E t r p x i)
        (printedLiteralSuccessorFields_at S hc E t r p y j) := by
    apply (printedLiteralRestriction_complete D L hc t r ht hlt p hs hP _ _).mpr
    intro U V hUV
    exact congrFun hK ⟨(U,V),hUV⟩
  apply printedConcreteMasterCorpus_successor_reverse S hc tag E Q T t r ht hlt p hs x y i j
    hP (hPrior r hlt) (hRead r hlt) ?_ hF
  cases p with
  | none => exact trivial
  | some q =>
    have hq := printedConcrete_parent_before_immediatePredecessor S gap r t ht hlt (some q) hs q rfl
    obtain ⟨mate,hMate⟩ := (hPrior q.rank.1 q.rank.2).1 (q.parent i)
    have he := printedSharedClass_compares_only_mated_address_parents S hc E t r ht hlt q hs
      x y (fun s h=>hP s (h.trans hlt)) hq i j mate (hRead q.rank.1 q.rank.2 _ _ hMate) hK
    change vertexEq D (C x) (C y) q.rank.1 (q.parent i) (q.parent j)
    simpa only [he] using hMate

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcretePaired_upperKey_vertexEq


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000

namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {T : Rank a→List ℕ→PrintedRestrictionCode→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem original_prior_coordinates_iff (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (r : Rank a) (hr : r.1<k.1) (i j : ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q T
    (F false).perm r i=(F true).perm r j ↔ vertexEq (printedDiagramSpec S) (C x) (C y) r i j := by
  obtain ⟨M,hM⟩ := R.prior
  rw [hM r hr i,Equiv.apply_eq_iff_eq]
  exact ⟨fun e=>(M.matchesValue r hr i j).mpr e.symm,
    fun e=>((M.matchesValue r hr i j).mp e).symm⟩

theorem original_atOrBeforeSplit_vertexOwner (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (r : Rank a) (hr : r.1≤k.1) (i j : ℕ)
    (hv : let C := printedConcreteMasterCorpus S hc tag E Q T
      vertexEq (printedDiagramSpec S) (C x) (C y) r i j) :
    P.vertexOwner S k r false ((F false).perm r i)=
      P.vertexOwner S k r true ((F true).perm r j) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  by_cases h : r.1<k.1
  · have he := (R.original_prior_coordinates_iff r h i j).mpr hv
    simp [PairWindowSpec.vertexOwner,h,he]
  have rk : r=k := Subtype.ext (le_antisymm hr (le_of_not_gt h))
  subst r
  have hp : (actualPairRankPosition S P k k false ((F false).perm k i)).1=
      (actualPairRankPosition S P k k true ((F true).perm k j)).1 := by
    cases hh : parentSpec (D.shape k) with
    | none =>
      have hn := hh
      rw [(printedDiagramAddressData S).nodeParent] at hn
      exact (scheduleNode S k).physicalParent_eq_of_unaddressed hn _ _
    | some p =>
      have hParents : vertexEq D (C x) (C y) p.rank.1 (p.parent i) (p.parent j) := by
        cases hS : D.shape k with
        | base _ => simp [hS,parentSpec] at hh
        | limit _ _ _ => simp [hS,parentSpec] at hh
        | successor q he o =>
          have hObj : o=some p := by simpa [hS,parentSpec] using hh
          have H := (vertexEq_shapeCast D (C x) (C y) k _ hS i j).mp hv
          change _ ∧ parentEq (fun f=>vertexEq D (C x) (C y) f.1) o i j at H
          have e := H.2
          rwa [hObj] at e
      have H₀ := actualPairRankPosition_parent S P k k false p hh ((F false).perm k i)
      have H₁ := actualPairRankPosition_parent S P k k true p hh ((F true).perm k j)
      rw [(F false).parent k p hh] at H₀
      rw [(F true).parent k p hh] at H₁
      exact (scheduleNode S k).physicalParentCode.injective
        (H₀.trans (((R.original_prior_coordinates_iff p.rank.1 p.rank.2 _ _).mpr hParents).trans H₁.symm))
  exact (R.splitOwner _ _ hp).mpr (by simpa only [Equiv.symm_apply_apply] using hv)

theorem original_upperKey_owners (R : PrintedConcretePairReadback S hc tag E Q T k x y P F)
    (gap : PrintedWidthTwo (L:=L) a)
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (hT : ∀ r ℓ (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::ℓ) u≠T r (n::ℓ) v)
    (r t : Rank a) (ht : r.1+1=t.1) (hlt : r.1<t.1) (p : Option (ParentSpec t))
    (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ ht p)
    (hk : t.1≤k.1) (b c : Bool) (i j : ℕ)
    (hK : printedSharedSideKey S hc E t r ht hlt p hs x y (b,i)=
      printedSharedSideKey S hc E t r ht hlt p hs x y (c,j)) :
    P.vertexOwner S k t b ((F b).perm t i)=P.vertexOwner S k t c ((F c).perm t j) := by
  let D := printedDiagramSpec S
  have hL (e : PrintedAlphabetName D r) : e∈PrintedSharedNamesLeft D x y r :=
    printedNameCounterpart_below_prefix D hP (hlt.trans_le hk) e
  have hR (e : PrintedAlphabetName D r) : e∈PrintedSharedNamesRight D x y r :=
    printedNameCounterpart_below_prefix D ((prefixEquivalence L hc D k.1).symm hP) (hlt.trans_le hk) e |>.imp
      (fun f h=>alphabetNameEq_symm D L hc h)
  have hCross (i j : ℕ)
      (H : printedSharedClassKeyLeft S hc E t r ht hlt p hs x y i=
        printedSharedClassKeyRight S hc E t r ht hlt p hs x y j) :=
    R.original_atOrBeforeSplit_vertexOwner t hk i j
      (printedConcretePaired_upperKey_vertexEq S gap hc tag E Q T hT r t ht hlt p hs x y
        (fun q hq=>hP q (hq.trans_le hk)) i j H)
  cases b <;> cases c
  · have hh := printedSharedClass_left_injective_of_no_private S hc E t r ht hlt p hs x y hL hK
    rw [hh]
  · exact hCross i j hK
  · exact (hCross j i hK.symm).symm
  · have hh := printedSharedClass_right_injective_of_no_private S hc E t r ht hlt p hs x y hR hK
    rw [hh]

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.original_upperKey_owners

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem printedActualCorpus_terminal_limit_seeded_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (old W : List ℕ)
    (hW : ∀ n∈W,firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x n=n) (F : Finset ℕ) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ m∈parts part,
      printedWordBodyRoster D L hc (E.read r) (List ℕ) x i=(old,m,W)) ∧
      (∀ n (hn : n<old.length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C r i) : ℕ→ℕ) n=old[n]'hn) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let used := F.image (fun i=>(f i).2.1)
  obtain ⟨m,hm,hk,hScore⟩ := hA part [] (used.sup id+1) (by simp [PrintedTrialLegal])
  have hBody : (old,m,W)∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2]
    exact hW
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


end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
/-- A finite path prefix can be pulled through the actual rank re-enumeration,
and extending its inverse prefix is sufficient for every requested digit. -/
theorem concrete_normalized_limitPrefix_readback {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (F : RawReindexing (printedDiagramSpec S)) (x : Diagram (printedDiagramSpec S))
    (word : List ℕ) (i : ℕ)
    (hOld : let v : ℕ→ℕ := fun n=>word[n]?.getD 0
      let old := printedActualInitialPath S r hr F v word.length
      ∀ n (hn : n<old.length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (x r i) : ℕ→ℕ) n=old[n]'hn) :
    ∀ n (hn : n<word.length),
      (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr))
        (F.map x r (F.perm r i)) : ℕ→ℕ) n=word[n]'hn := by
  let v : ℕ→ℕ := fun n=>word[n]?.getD 0
  let H := F.paths r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)
  let old := printedActualInitialPath S r hr F v word.length
  let w : ℕ→ℕ := Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (x r i)
  have hOld' (j : ℕ) (hj : j<word.length) : w j=H.symm v j := by
    let hi : j<old.length := (printedActualInitialPath_length S r hr F v word.length).symm ▸ hj
    exact (hOld j hi).trans (List.getElem_ofFn hi)
  intro n hn
  rw [F.cast_map_entry r _ (scheduleShape_limit S r hr) x i]
  change H w n=_
  have hh : prefixRead n (S.words r n) (H w)=prefixRead n (S.words r n) v := by
    rw [←H.apply_symm_apply v, F.path, F.path]
    congr 1
    apply congrArg (S.words r n)
    funext j
    exact hOld' j.1 (j.2.trans_le (Nat.succ_le_of_lt hn))
  have hEq := congrFun ((S.words r n).injective hh) (Fin.last n)
  change H w n=v n at hEq
  exact hEq.trans (by simp [v,List.getElem?_eq_getElem hn])

/-- Actual finite limit-path donors in an arbitrary normalized concrete corpus.
No readback witness is needed for a single side: use the inverse motion on the
finitely many old upper endpoints and the ordered path request. -/
theorem printedConcreteNormalized_sideLimitExtension {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (F : Bool→RawReindexing (printedDiagramSpec S)) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    PrintedSideOrdinaryLimitExtension S P k (fun b=>(F b).map (C (z b))) := by
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
  change PrintedSideOrdinaryLimitExtension S P k (fun b=>(F b).map (C (z b)))
  intro b r hr _ _ word upper hUpper N
  let g := F b
  let old := printedActualInitialPath S r hr g (fun n=>word[n]?.getD 0) word.length
  let V := N.image (g.perm r).symm
  have hForward : ∀ i∉V,g.perm r i∉N := by
    intro i hi hh
    exact hi ((Equiv.symm_apply_apply _ i) ▸ Finset.mem_image_of_mem _ hh)
  have assemble : (∃ i∉V,
      (∀ n (hn : n<old.length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C (z b) r i) : ℕ→ℕ) n=old[n]'hn) ∧
      (∀ t ht,∀ e∈upper t ht,
        occurrenceReadRaw P S k (fun b=>C (z b))
          (.bit b r t ht ((g.perm t).symm e.1) i)=e.2)) →
      ∃ i∉N,
        (∀ n (hn : n<word.length),
           (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (g.map (C (z b)) r i) : ℕ→ℕ) n=word[n]'hn) ∧
        (∀ t ht,∀ e∈upper t ht,
          occurrenceReadRaw P S k (fun d=>(F d).map (C (z d))) (.bit b r t ht e.1 i)=e.2) := by
    rintro ⟨i,hi,hOld,hOut⟩
    refine ⟨g.perm r i,hForward i hi,concrete_normalized_limitPrefix_readback S r hr g (C (z b)) word i hOld,?_⟩
    intro t ht e he
    have H := congrArg (fun c : PrintedPairFibre=>c.2.2)
        (P.normalizedOccurrenceRead_reindex S k (fun d=>C (z d)) F
          (.bit b r t ht ((g.perm t).symm e.1) i))
    change occurrenceReadRaw P S k (fun d=>(F d).map (C (z d)))
      (.bit b r t ht (g.perm t ((g.perm t).symm e.1)) (g.perm r i)) =
      occurrenceReadRaw P S k (fun d=>C (z d)) (.bit b r t ht ((g.perm t).symm e.1) i) at H
    rw [Equiv.apply_symm_apply] at H
    exact H.trans (hOut t ht e he)
  apply assemble
  by_cases ht : ∃ t : Rank a,r.1+1=t.1
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨p,hlt,hs⟩ := shape_at_successor ht ((printedDiagramSpec S).shape t)
    let u := (upper t ht).map (fun e=>((g.perm t).symm e.1,e.2))
    have hu : (u.map Prod.fst).Nodup := by
      change (((upper t ht).map _).map Prod.fst).Nodup
      simpa only [List.map_map,Function.comp_def] using
        (hUpper t ht).map (g.perm t).symm.injective
    obtain ⟨i,hi,_,hOld,hOut⟩ :=
      printedActualCorpus_ordinary_limit_donor S hc tag E Q parts A hA r hr t ht hlt p hs (z b) 0 old u V hu
    refine ⟨i,hi,hOld,?_⟩
    intro t' ht' e he
    have eq : t'=t := Subtype.ext (ht'.symm.trans ht)
    subst t'
    rw [occurrenceReadRaw_bit P S k _ b t ⟨r,hlt⟩ ht _ _ p hs]
    exact hOut _ (List.mem_map_of_mem he)
  · obtain ⟨i,hi,_,hOld⟩ :=
      printedActualCorpus_terminal_limit_seeded_donor S hc tag E Q parts A hA r hr (z b) 0 old []
        (by simp) V
    exact ⟨i,hi,hOld,fun t h=>False.elim (ht ⟨t,h⟩)⟩
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.concrete_normalized_limitPrefix_readback
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteNormalized_sideLimitExtension

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def PrintedPairedFiniteWord.side {a : Ordinal.{u}} {D : DiagramSpec a} {x y : Diagram D}
    {r : Rank a} (w : PrintedPairedFiniteWord D x y r) (b : Bool) : List (PrintedAlphabetName D r) :=
  if b then w.1.2 else w.1.1

/-- All upper requests are realized by one actual moving register, for
both original sides at once. The physical seed word is retained, not
replaced by its alphabet-equivalent canonical representatives. -/
theorem printedConcretePaired_upperRegister {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r t : Rank a) (ht : r.1+1=t.1) (hlt : r.1<t.1) (p : Option (ParentSpec t))
    (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ ht p)
    (x y : Diagram (printedDiagramSpec S))
    (fixed seed : PrintedPairedFiniteWord (printedDiagramSpec S) x y r)
    (upper : List ((Bool×ℕ)×Bool))
    (hUp : let K := printedSharedSideKey S hc E t r ht hlt p hs x y
      ∀ q∈upper, ∀ e∈upper, K q.1=K e.1 → q.2=e.2)
    (tail : ℕ→List ℕ) (part bound : ℕ) :
    let D := printedDiagramSpec S
    let z := fun b : Bool=>if b then y else x
    ∃ (W : Bool→List ℕ) (m : ℕ), m∈parts part ∧ bound≤m ∧
      (∀ b j,j∈W b → firstAlphabetOccurrence D L hc (E.read r) (z b) j=j) ∧
      List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j)) (W false) (W true) ∧
      seed.1.1.length≤(W false).length ∧
      (∀ q∈upper, A (printedLookupKey tag t (m::tail (W false).length)
        (printedLiteralRestriction D t r ht hlt p hs (z q.1.1)
          (printedLiteralSuccessorFields_at S hc E t r p (z q.1.1) q.1.2)
          (fixed.side q.1.1++(W q.1.1).map (E.read r))))=q.2) := by
  let D := printedDiagramSpec S
  let z := fun b : Bool=>if b then y else x
  let word := fixed.append seed
  let K := printedSharedSideKey S hc E t r ht hlt p hs x y
  obtain ⟨more,hDet⟩ := printedSharedSideKey_make_finite_detector S hc E t r ht hlt p hs x y word
    (upper.map Prod.fst)
  let extra := seed.append more
  let W := fun b=>printedCanonicalTestNumbers D L hc E (z b) (extra.side b)
  have hCan (b : Bool) := printedCanonicalTestNumbers_spec D L hc E (z b) (extra.side b)
  have hPair : List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j))
      (W false) (W true) := by
    exact List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp
      (printedForall₂_alphabet_rebase_words D L hc extra.2 (hCan false).2 (hCan true).2))
  let R (q : Bool×ℕ) := printedLiteralRestriction D t r ht hlt p hs (z q.1)
    (printedLiteralSuccessorFields_at S hc E t r p (z q.1) q.2) (fixed.side q.1++(W q.1).map (E.read r))
  have hRead (q : Bool×ℕ) : K q (word.append more)=R q := by
    have hWords (b : Bool) :
        List.Forall₂ (AlphabetNameEq D (z b) (z b))
          ((word.append more).side b) (fixed.side b++(W b).map (E.read r)) := by
      have hEq : (word.append more).side b=fixed.side b++extra.side b := by
        cases b <;> simp [word,extra,PrintedPairedFiniteWord.side,PrintedPairedFiniteWord.append,List.append_assoc]
      rw [hEq]
      exact printedForall₂_append
        (List.forall₂_same.mpr (fun d _=>alphabetNameEq_refl D L hc (z b) d)) (hCan b).2
    have hSem := printedLiteralRestriction_semantic D L hc t r ht hlt p hs
      ((prefixEquivalence L hc D t.1).refl (z q.1))
      (printedLiteralFieldsCorrespond_refl D L hc (z q.1)
        (printedLiteralSuccessorFields_at S hc E t r p (z q.1) q.2)) (hWords q.1)
    rcases q with ⟨b,j⟩
    cases b <;> exact hSem
  let test (q : (Bool×ℕ)×Bool) := (printedLookupVariableLabel tag t (tail (W false).length) (R q.1),q.2)
  have hMoving : ∀ v∈upper.map test,∃ c,Sum.inr c∈v.1 := by
    intro v hv
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨0,by simp [test,printedLookupVariableLabel]⟩
  have hCompat : ∀ v∈upper.map test,∀ w∈upper.map test,v.1=w.1→v.2=w.2 := by
    intro v hv w hw he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp hw
    have hEval := congrArg (printedTrialEval 0) he
    simp only [test,printedLookupVariableLabel_eval] at hEval
    have hR := congrArg (fun u : Rank a×List ℕ×PrintedRestrictionCode=>u.2.2)
      (printedLookupKey_injective tag (a₁:=(t,0::tail (W false).length,R q.1))
        (a₂:=(t,0::tail (W false).length,R e.1)) hEval)
    have hK := (hDet q.1 (List.mem_map_of_mem hq) e.1 (List.mem_map_of_mem he')).mp
      ((hRead q.1).trans (hR.trans (hRead e.1).symm))
    exact hUp q hq e he' hK
  obtain ⟨m,hm,hb,hScore⟩ := printedLookup_compatible_offset_packet parts A hA (upper.map test)
    hMoving hCompat part bound
  refine ⟨W,m,hm,hb,fun b=>(hCan b).1,hPair,?_,?_⟩
  · have hLen := (hCan false).2.length_eq
    rw [List.length_map] at hLen
    rw [←hLen]
    change seed.1.1.length<=(seed.1.1++more.1.1).length
    simp
  · intro q hq
    have h := hScore (test q) (List.mem_map_of_mem hq)
    simpa only [test,printedLookupVariableLabel_eval] using h

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcretePaired_upperRegister

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

/-- A fixed actual catalogue register and word, with finite reservation. -/
theorem printedConcrete_wordBody_at_register {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (x : Diagram (printedDiagramSpec S)) (σ : Type) [Countable σ] [Nonempty σ]
    (old : σ) (W : List ℕ) (m : ℕ) (F : Finset ℕ)
    (hW : ∀ j∈W,firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x j=j)
    (hm : (F.image (fun i=>(printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) σ x i).2.1)).sup id<m) :
    ∃ i∉F,printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) σ x i=(old,m,W) := by
  let f := printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) σ x
  have hBody : (old,m,W)∈range f := by
    rw [(printedWordBodyRoster_bijective (printedDiagramSpec S) L hc (E.read r) σ x).2]
    exact hW
  obtain ⟨i,hI⟩ := hBody
  refine ⟨i,fun hi=>?_,hI⟩
  have H := Finset.le_sup (f:=id) (Finset.mem_image_of_mem (fun i=>(f i).2.1) hi)
  rw [hI] at H
  exact (not_le_of_gt hm) H

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3700000

/-- Actual corresponding nonreserved bottom donors. Both sides meet the
same payload cylinder and one compatible family of upper tests. -/
theorem printedActualCorpus_paired_common_bottom_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : r.1=0) (hb : (printedDiagramSpec S).shape r=.base hr)
    (t : Rank a) (ht : r.1+1=t.1) (hlt : r.1<t.1) (p : Option (ParentSpec t))
    (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ ht p)
    (x y : Diagram (printedDiagramSpec S))
    (upper : List ((Bool×ℕ)×Bool))
    (hUp : let K := printedSharedSideKey S hc E t r ht hlt p hs x y
      ∀ q∈upper, ∀ e∈upper, K q.1=K e.1 → q.2=e.2)
    (part : ℕ) (O : Set PrintedCantor)
    (hO : ∀ m∈parts part, ∀ n z, Q.encode m n z∈O)
    (F : Bool→Finset ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    let z := fun b : Bool=>if b then y else x
    ∃ i : Bool→ℕ, (∀ b,i b∉F b) ∧ vertexEq D (C x) (C y) r (i false) (i true) ∧
      (∀ b,Eq.mp (congrArg Shape.Entry hb) (C (z b) r (i b))∈O) ∧
      (∀ b,(printedWordBodyRoster D L hc (E.read r) Unit (z b) (i b)).2.2≠[]) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry hs) (C (z q.1.1) t q.1.2) : ℕ→Bool) (i q.1.1)=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z := fun b : Bool=>if b then y else x
  let bdy := fun b=>printedWordBodyRoster D L hc (E.read r) Unit (z b)
  let M (b : Bool) := ((F b).image (fun i=>(bdy b i).2.1)).sup id
  let fixed : PrintedPairedFiniteWord D x y r := ⟨([],[]),.nil⟩
  let seed : PrintedPairedFiniteWord D x y r :=
    ⟨([.dummy r],[.dummy r]),.cons (by simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq]) .nil⟩
  obtain ⟨W,m,hm,hM,hW,hPair,hLen,hOut⟩ := printedConcretePaired_upperRegister S hc tag E parts A hA
    r t ht hlt p hs x y fixed seed upper hUp (fun n=>[n]) part (max (M false) (M true)+1)
  have hWLen (b : Bool) : (W b).length=(W false).length := by
    cases b
    · rfl
    · exact hPair.length_eq.symm
  have hN (b : Bool) : M b<m := by
    have h : M b≤max (M false) (M true) := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega
  have hex (b : Bool) := printedConcrete_wordBody_at_register S hc E r (z b) Unit () (W b)
    m (F b) (hW b) (hN b)
  choose i hFresh hI₀ using hex
  have hI (b : Bool) : bdy b (i b)=((),m,W b) := hI₀ b
  have hp' : List.Forall₂ (AlphabetNameEq D x y) ((W false).map (E.read r)) ((W true).map (E.read r)) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_map_left_iff.mpr hPair)
  have hEq : vertexEq D (C x) (C y) r (i false) (i true) := by
    apply (vertexEq_shapeCast D _ _ r _ hb _ _).mpr
    change Eq.mp (congrArg Shape.Entry hb) (C x r (i false))=
      Eq.mp (congrArg Shape.Entry hb) (C y r (i true))
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb x _,
      printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb y _]
    unfold printedCorpusBottom
    apply (printedBottomBodyReal_complete S E Q r hr hb x y _ _).mpr
    change (bdy false (i false)).2.1=(bdy true (i true)).2.1 ∧ List.Forall₂ (AlphabetNameEq D x y)
      ((bdy false (i false)).2.2.map (E.read r)) ((bdy true (i true)).2.2.map (E.read r))
    rw [hI false,hI true]
    exact ⟨rfl,hp'⟩
  refine ⟨i,hFresh,hEq,?_,?_,?_⟩
  · intro b
    change Eq.mp (congrArg Shape.Entry hb) (C (z b) r (i b))∈O
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb (z b) _]
    change printedBottomBodyReal S E Q r hr hb (z b) (bdy b (i b))∈O
    rw [hI b]
    exact hO m hm _ _
  · intro b
    change (bdy b (i b)).2.2≠[]
    rw [hI b]
    intro hh
    have eq : (W b).length=0 := by change W b=[] at hh; simp [hh]
    rw [hWLen b] at eq
    change 1≤(W false).length at hLen
    omega
  · intro q hq
    let b := q.1.1
    have hRender : renderedPrintedOutput S hc E (z b) r (i b)=
        ⟨[m,(W false).length],(W b).map (E.read r)⟩ := by
      rw [renderedPrintedOutput_base_data S hc E r hr hb (z b) _]
      change renderPrintedBottom E (bdy b (i b))=_
      rw [hI b]
      simp [renderPrintedBottom,hWLen b]
    change (Eq.mp (congrArg Shape.Entry hs) (C (z b) t q.1.2) : ℕ→Bool) (i b)=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T t r ht hlt p hs (z b) q.1.2 (i b)]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hRender]
    have hFixed : fixed.side b=[] := by cases b <;> rfl
    have HH := hOut q hq
    change A (printedLookupKey tag t [m,(W false).length]
      (printedLiteralRestriction D t r ht hlt p hs (z b)
        (printedLiteralSuccessorFields_at S hc E t r p (z b) q.1.2)
        (fixed.side b++(W b).map (E.read r))))=q.2 at HH
    simpa only [hFixed,List.nil_append] using HH

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_paired_common_bottom_donor

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 5700000

private theorem concrete_forall₂_flatten {α β : Type*} (R : α→β→Prop)
    {u : List (List α)} {v : List (List β)} (h : List.Forall₂ (List.Forall₂ R) u v) :
    List.Forall₂ R u.flatten v.flatten := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact printedForall₂_append h ih

private theorem concrete_limit_old_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a)
    (w : List ℕ) (n : Fin w.length) :
    renderedFinitePrefixNode w n (S.words r)=
      prefixRead n.1 (S.words r n.1) (fun j=>w[j]?.getD 0) := by
  unfold renderedFinitePrefixNode prefixRead
  apply congrArg (S.words r n.1)
  funext j
  exact (by simp [List.getElem?_eq_getElem (j.2.trans_le (Nat.succ_le_of_lt n.2))])

/-- Genuine paired limit donation with two actual, independently coded
finite old paths. Equalities of actual rung vertices, not equality of their
numeric indices, force matched prefix words and exact corpus correspondence. -/
theorem printedActualCorpus_paired_common_limit_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hT : ∀ r ℓ (R S : PrintedRestrictionCode), R≠S →
      ∃ n, A (printedLookupKey tag r (n::ℓ) R)≠A (printedLookupKey tag r (n::ℓ) S))
    (r : Rank a) (hr : IsSuccLimit r.1)
    (t : Rank a) (ht : r.1+1=t.1) (hlt : r.1<t.1) (p : Option (ParentSpec t))
    (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ ht p)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (old : Bool→List ℕ) (hLen : (old false).length=(old true).length)
    (hAgree : let D := printedDiagramSpec S
      let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
      ∀ n (h₀ : n<(old false).length) (h₁ : n<(old true).length),
        vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
          (renderedFinitePrefixNode (old false) ⟨n,h₀⟩ (S.words r))
          (renderedFinitePrefixNode (old true) ⟨n,h₁⟩ (S.words r)))
    (upper : List ((Bool×ℕ)×Bool))
    (hUp : let K := printedSharedSideKey S hc E t r ht hlt p hs x y
      ∀ q∈upper, ∀ e∈upper, K q.1=K e.1 → q.2=e.2)
    (part : ℕ) (F : Bool→Finset ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    let z := fun b : Bool=>if b then y else x
    ∃ i : Bool→ℕ, (∀ b,i b∉F b) ∧ vertexEq D (C x) (C y) r (i false) (i true) ∧
      (∀ b n (hn : n<(old b).length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C (z b) r (i b)) : ℕ→ℕ) n=(old b)[n]'hn) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry hs) (C (z q.1.1) t q.1.2) : ℕ→Bool) (i q.1.1)=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z := fun b : Bool=>if b then y else x
  let bdy := fun b=>printedWordBodyRoster D L hc (E.read r) (List ℕ) (z b)
  let M (b : Bool) := ((F b).image (fun i=>(bdy b i).2.1)).sup id
  let O (b : Bool) (n : Fin (old b).length) :=
    renderedPrintedOutput S hc E (z b) (scheduleLadder L r hr n.1).1
      (renderedFinitePrefixNode (old b) n (S.words r))
  let V (b : Bool) (n : Fin (old b).length) :=
    (O b n).word.map (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r
      (scheduleLadder L r hr n.1).2.le)
  let words := fun b=>List.ofFn (V b)
  let labels := fun b=>List.ofFn (fun n=>(O b n).label)
  have hRead (q : Rank a) (hq : q.1<r.1) :=
    (printedCorpusRankInterface_of_trials S hc tag E Q T hT q x y (fun j hj=>hP j (hj.trans hq))).readback
  have hAt (n : ℕ) (h₀ : n<(old false).length) (h₁ : n<(old true).length) :
      (O false ⟨n,h₀⟩).label=(O true ⟨n,h₁⟩).label ∧
      List.Forall₂ (AlphabetNameEq D x y) (V false ⟨n,h₀⟩) (V true ⟨n,h₁⟩) := by
    have e := hRead (scheduleLadder L r hr n).1 (scheduleLadder L r hr n).2 _ _ (hAgree n h₀ h₁)
    refine ⟨e.1,?_⟩
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (e.2.imp (fun u v he=>(printedNameLift_preserves_reflects D x y _ _
        (scheduleLadder L r hr n).2.le u v).mpr he)))
  have hLabels : labels false=labels true := by
    apply List.ext_getElem
    · simpa only [labels,List.length_ofFn] using hLen
    · intro n h₀ h₁
      simp only [labels,List.getElem_ofFn]
      exact (hAt n _ _).1
  have hWords : List.Forall₂ (List.Forall₂ (AlphabetNameEq D x y)) (words false) (words true) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simpa only [words,List.length_ofFn] using hLen,?_⟩
    intro n h₀ h₁
    simp only [words,List.get_eq_getElem,List.getElem_ofFn]
    exact (hAt n _ _).2
  let fixed : PrintedPairedFiniteWord D x y r :=
    ⟨((words false).flatten,(words true).flatten),concrete_forall₂_flatten _ hWords⟩
  let seed : PrintedPairedFiniteWord D x y r := ⟨([],[]),.nil⟩
  let tail := fun n=>[n,(old false).length]++(labels false).flatMap (fun l=>l.length::l)
  obtain ⟨W,m,_,hM,hW,hPair,_,hOut⟩ := printedConcretePaired_upperRegister S hc tag E parts A hA
    r t ht hlt p hs x y fixed seed upper hUp tail part (max (M false) (M true)+1)
  have hN (b : Bool) : M b<m := by
    have h : M b≤max (M false) (M true) := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega
  have hex (b : Bool) := printedConcrete_wordBody_at_register S hc E r (z b) (List ℕ) (old b) (W b)
    m (F b) (hW b) (hN b)
  choose i hFresh hI₀ using hex
  have hI (b : Bool) : bdy b (i b)=(old b,m,W b) := hI₀ b
  have hEq : vertexEq D (C x) (C y) r (i false) (i true) := by
    have hPrior := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT r.1 x y).mpr hP
    apply printedConcreteMasterCorpus_limit_reverse S hc tag E Q T r hr x y _ _
      (printedMasterCorpus_limit_earlier_reverse S hc tag E Q T r hr x y hP hPrior hRead)
    change (bdy false (i false)).1.length=(bdy true (i true)).1.length ∧
      (bdy false (i false)).2.1=(bdy true (i true)).2.1 ∧
      List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j))
        (bdy false (i false)).2.2 (bdy true (i true)).2.2 ∧
      ∀ (n : ℕ) (h₀ : n<(bdy false (i false)).1.length) (h₁ : n<(bdy true (i true)).1.length),
        vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
          (prefixRead n (S.words r n) (fun l=>(bdy false (i false)).1[l]?.getD 0))
          (prefixRead n (S.words r n) (fun l=>(bdy true (i true)).1[l]?.getD 0))
    rw [hI false,hI true]
    refine ⟨hLen,rfl,hPair,?_⟩
    intro n h₀ h₁
    exact (concrete_limit_old_read S r (old false) ⟨n,h₀⟩) ▸
      ((concrete_limit_old_read S r (old true) ⟨n,h₁⟩) ▸ hAgree n h₀ h₁)
  refine ⟨i,hFresh,hEq,?_,?_⟩
  · intro b n hn
    change (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C (z b) r (i b)) : ℕ→ℕ) n=_
    rw [printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr (z b) _]
    have hz : ∀ hn : n<(bdy b (i b)).1.length,
        printedDirectCorpusLimitPath S hc tag E r hr (z b) (i b) n=(bdy b (i b)).1[n]'hn :=
      fun hnt=>printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr (z b) (i b) n hnt
    rw [hI b] at hz
    exact hz hn
  · intro q hq
    let b := q.1.1
    have hRender : renderedPrintedOutput S hc E (z b) r (i b) =
        renderPrintedLimit E (old b,m,W b) (labels b) (words b) := by
      rw [renderedPrintedOutput_limit_data S hc E r hr (z b) _]
      have hh (c : NumberedWordBody (List ℕ)) (e : c=(old b,m,W b)) :
          renderPrintedLimit E c
            (List.ofFn (fun n : Fin c.1.length=>(renderedPrintedOutput S hc E (z b)
              (scheduleLadder L r hr n.1).1 (renderedFinitePrefixNode c.1 n (S.words r))).label))
            (List.ofFn (fun n : Fin c.1.length=>(renderedPrintedOutput S hc E (z b)
              (scheduleLadder L r hr n.1).1 (renderedFinitePrefixNode c.1 n (S.words r))).word.map
                (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r
                  (scheduleLadder L r hr n.1).2.le))) =
            renderPrintedLimit E (old b,m,W b) (labels b) (words b) := by
        subst c
        rfl
      exact hh _ (hI b)
    have hWord : fixed.side b=(words b).flatten := by cases b <;> rfl
    have hTail : (renderPrintedLimit E (old b,m,W b) (labels b) (words b)).label=m::tail (W false).length := by
      have h₁ : (W b).length=(W false).length := by cases b; rfl; exact hPair.length_eq.symm
      have h₂ : (old b).length=(old false).length := by cases b; rfl; exact hLen.symm
      have h₃ : labels b=labels false := by cases b; rfl; exact hLabels.symm
      simp [renderPrintedLimit,tail,h₁,h₂,h₃]
    change (Eq.mp (congrArg Shape.Entry hs) (C (z b) t q.1.2) : ℕ→Bool) (i b)=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T t r ht hlt p hs (z b) q.1.2 (i b)]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hRender,hTail]
    have HH := hOut q hq
    change T t (m::tail (W false).length)
      (printedLiteralRestriction D t r ht hlt p hs (z b)
        (printedLiteralSuccessorFields_at S hc E t r p (z b) q.1.2)
        (fixed.side b++(W b).map (E.read r)))=q.2 at HH
    simpa only [hWord,renderPrintedLimit] using HH

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_paired_common_limit_donor

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 6700000

namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {A : List ℕ→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem normalized_commonPrefix_finite_trial
    (R : PrintedConcretePairReadback S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) k x y P F)
    (gap : PrintedWidthTwo (L:=L) a)
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (hT : ∀ r ℓ (u v : PrintedRestrictionCode),u≠v→
      ∃ n,A (printedLookupKey tag r (n::ℓ) u)≠A (printedLookupKey tag r (n::ℓ) v))
    (parts : ℕ→Set ℕ)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word)
    (r t : Rank a) (hr : r.1<k.1) (ht : r.1+1=t.1)
    (w : (scheduleNode S r).physicalParent)
    (baseWord : List Bool) (pathWord : List ℕ)
    (lower : ∀ q : Rank a,q.1+1=r.1→List (ℕ×Bool))
    (hLower : ∀ q h,((lower q h).map Prod.fst).Nodup)
    (upper : List ((Bool×ℕ)×Bool))
    (hUpper : ∀ u∈upper,∀ v∈upper,
      P.vertexOwner S k t u.1.1 u.1.2=P.vertexOwner S k t v.1.1 v.1.2→u.2=v.2)
    (N : Finset ℕ) :
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T
    let X := fun b=>(F b).map (C (if b then y else x))
    ∃ i∉N,(actualPairRankPosition S P k r false i).1=w ∧
      (∀ h0, occurrenceReadRaw P S k X (.base false r h0 i)∈printedFiniteWordCylinder baseWord) ∧
      (∀ hp, ∀ n (hn : n<pathWord.length),occurrenceReadRaw P S k X (.path false r hp i) n=pathWord[n]'hn) ∧
      (∀ q h,∀ e∈lower q h,occurrenceReadRaw P S k X (.bit false q r h i e.1)=e.2) ∧
      (∀ e∈upper,occurrenceReadRaw P S k X (.bit e.1.1 r t ht e.1.2 i)=e.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let z := fun b : Bool=>if b then y else x
  let X := fun b=>(F b).map (C (z b))
  let uf (e : (Bool×ℕ)×Bool) := ((e.1.1,((F e.1.1).perm t).symm e.1.2),e.2)
  let U := upper.map uf
  let Fn (b : Bool) := N.image ((F b).perm r).symm
  have hAvoid (i : ℕ) (hi : i∉Fn false) : (F false).perm r i∉N := by
    intro hh
    exact hi ((Equiv.symm_apply_apply _ i) ▸ Finset.mem_image_of_mem _ hh)
  obtain ⟨p,hlt,hs⟩ := shape_at_successor ht (D.shape t)
  have htK : t.1≤k.1 := ht ▸ add_one_le_iff.mpr hr
  have hU : ∀ u∈U,∀ v∈U,printedSharedSideKey S hc E t r ht hlt p hs x y u.1=
        printedSharedSideKey S hc E t r ht hlt p hs x y v.1→u.2=v.2 := by
    intro u hu v hv he
    obtain ⟨u₀,hu₀,eu⟩ := (List.mem_map (f:=uf)).mp hu
    obtain ⟨v₀,hv₀,ev⟩ := (List.mem_map (f:=uf)).mp hv
    subst u
    subst v
    have hh := R.original_upperKey_owners gap hP hT r t ht hlt p hs htK u₀.1.1 v₀.1.1 _ _ he
    change P.vertexOwner S k t u₀.1.1 ((F u₀.1.1).perm t (((F u₀.1.1).perm t).symm u₀.1.2))=
      P.vertexOwner S k t v₀.1.1 ((F v₀.1.1).perm t (((F v₀.1.1).perm t).symm v₀.1.2)) at hh
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
    exact hUpper u₀ hu₀ v₀ hv₀ hh
  have hAlign (i : Bool→ℕ) (hEq : vertexEq D (C x) (C y) r (i false) (i true)) (b : Bool) :
      (F b).perm r (i b)=(F false).perm r (i false) := by
    cases b
    · rfl
    · exact ((R.original_prior_coordinates_iff r hr _ _).mpr hEq).symm
  have hOutMove (i : Bool→ℕ) (hEq : vertexEq D (C x) (C y) r (i false) (i true))
      (hOut : ∀ q∈U, (Eq.mp (congrArg Shape.Entry hs) (C (z q.1.1) t q.1.2) : ℕ→Bool) (i q.1.1)=q.2) :
      ∀ e∈upper,occurrenceReadRaw P S k X (.bit e.1.1 r t ht e.1.2 ((F false).perm r (i false)))=e.2 := by
    intro e he
    let b := e.1.1
    have hB := printedNormalize_bit_at_image S P k F (fun b=>C (z b)) b r t ht
      (((F b).perm t).symm e.1.2) (i b)
    rw [Equiv.apply_symm_apply,hAlign i hEq b,occurrenceReadRaw_bit P S k _ b t ⟨r,hlt⟩ ht _ _ p hs] at hB
    exact hB.trans (hOut _ (List.mem_map_of_mem he))
  cases hR : D.shape r with
  | base h0 =>
    obtain ⟨part,hPart⟩ := hPool baseWord
    obtain ⟨i,hi,hEq,hBase,_,hOut⟩ := printedActualCorpus_paired_common_bottom_donor
      S hc tag E Q parts A hA r h0 hR t ht hlt p hs x y U hU part _ hPart Fn
    have hNP : parentSpec (D.shape r)=none := by rw [hR]; rfl
    refine ⟨(F false).perm r (i false),hAvoid _ (hi false),
      (printedNormalize_Parent_iff S P k r (F false) false none hNP w _).mpr trivial,?_,?_,?_,hOutMove i hEq hOut⟩
    · intro he
      rw [occurrenceReadRaw_base P S k _ false r he _ hR,(F false).cast_map_entry r _ hR]
      exact hBase false
    · intro he
      exact (he.ne_bot h0).elim
    · intro q h
      exact (not_lt_of_ge (h0 ▸ bot_le) ((lt_add_one _).trans_eq h)).elim
  | limit hp ladder code =>
    let v : ℕ→ℕ := fun j=>pathWord[j]?.getD 0
    let old (b : Bool) := printedActualInitialPath S r hp (F b) v pathWord.length
    have hLen (b : Bool) : (old b).length=pathWord.length :=
      printedActualInitialPath_length S r hp (F b) v pathWord.length
    have hOldAgree (n : ℕ) (h₀ : n<(old false).length) (h₁ : n<(old true).length) :
        vertexEq D (C x) (C y) (scheduleLadder L r hp n).1
          (renderedFinitePrefixNode (old false) ⟨n,h₀⟩ (S.words r))
          (renderedFinitePrefixNode (old true) ⟨n,h₁⟩ (S.words r)) :=
      (R.original_prior_coordinates_iff _ ((scheduleLadder L r hp n).2.trans hr) _ _).mp
        ((printedActualInitialPath_reads S r hp (F false) v pathWord.length ⟨n,h₀⟩).trans
        (printedActualInitialPath_reads S r hp (F true) v pathWord.length ⟨n,h₁⟩).symm)
    obtain ⟨i,hi,hEq,hPath,hOut⟩ := printedActualCorpus_paired_common_limit_donor
      S hc tag E Q parts A hA hT r hp t ht hlt p hs x y
      (fun q hq=>hP q (hq.trans hr)) old ((hLen false).trans (hLen true).symm) hOldAgree U hU 0 Fn
    have hNP : parentSpec (D.shape r)=none := by rw [hR]; rfl
    refine ⟨(F false).perm r (i false),hAvoid _ (hi false),
      (printedNormalize_Parent_iff S P k r (F false) false none hNP w _).mpr trivial,?_,?_,?_,hOutMove i hEq hOut⟩
    · intro h0
      exact (hp.ne_bot h0).elim
    · intro he n hn
      rw [occurrenceReadRaw_path P S k _ false r he _ _ _ (scheduleShape_limit S r hp)]
      exact concrete_normalized_limitPrefix_readback S r hp (F false) (C x) pathWord _ (hPath false) n hn
    · intro q h
      exact (Order.not_isSuccLimit_add_one q.1 (h.symm ▸ hp)).elim
  | successor q hq pa =>
    have hNP : parentSpec (D.shape r)=pa := by rw [hR]; rfl
    let lo := (lower q.1 hq).map (fun e=>(((F false).perm q.1).symm e.1,e.2))
    have hLo : (lo.map Prod.fst).Nodup := by
      change (((lower q.1 hq).map _).map Prod.fst).Nodup
      simpa only [List.map_map,Function.comp_def] using
        (hLower q.1 hq).map ((F false).perm q.1).symm.injective
    let par (b : Bool) := printedMotionParent (F b).inverse pa ((scheduleNode S r).physicalParentCode w)
    have hPar : ∀ p,pa=some p→vertexEq D (C x) (C y) p.rank.1 (par false) (par true) := by
      intro p hp
      apply (R.original_prior_coordinates_iff p.rank.1 (p.rank.2.trans hr) _ _).mp
      simp only [par,hp,printedMotionParent,RawReindexing.inverse,Equiv.apply_symm_apply]
    have hCom : ∀ u∈lo, ∀ e∈(renderedPrintedOutput S hc E x q.1 u.1).word,
        e∈PrintedSharedNamesLeft D x y q.1 := by
      intro _ _ e _
      exact printedNameCounterpart_below_prefix D hP (q.2.trans hr) e
    let ux := (U.filter (fun e=>!e.1.1)).map (fun e=>(e.1.2,e.2))
    let uy := (U.filter (fun e=>e.1.1)).map (fun e=>(e.1.2,e.2))
    have hTags (b : Bool) (e : ℕ×Bool) :
        ((b,e.1),e.2)∈U ↔ e∈(if b then uy else ux) := by
      cases b
      · change _ ↔ e∈ux
        constructor
        · intro he
          exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨he,rfl⟩,rfl⟩
        · intro he
          obtain ⟨⟨⟨b,i⟩,c⟩,he,hEq⟩ := List.mem_map.mp he
          obtain ⟨hMem,hB⟩ := List.mem_filter.mp he
          cases b
          · cases hEq; exact hMem
          · simp at hB
      · change _ ↔ e∈uy
        constructor
        · intro he
          exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨he,rfl⟩,rfl⟩
        · intro he
          obtain ⟨⟨⟨b,i⟩,c⟩,he,hEq⟩ := List.mem_map.mp he
          obtain ⟨hMem,hB⟩ := List.mem_filter.mp he
          cases b
          · simp at hB
          · cases hEq; exact hMem
    have hJoint : ∀ u∈(ux.map (fun q=>((false,q.1),q.2)))++(uy.map (fun q=>((true,q.1),q.2))),
        ∀ v∈(ux.map (fun q=>((false,q.1),q.2)))++(uy.map (fun q=>((true,q.1),q.2))),
        printedSharedSideKey S hc E t r ht hlt p hs x y u.1=
          printedSharedSideKey S hc E t r ht hlt p hs x y v.1→u.2=v.2 := by
      have hIncl (u : (Bool×ℕ)×Bool) (hu : u∈
          (ux.map (fun q=>((false,q.1),q.2)))++(uy.map (fun q=>((true,q.1),q.2)))) : u∈U := by
        rcases List.mem_append.mp hu with he|he
        · obtain ⟨e,he₀,ee⟩ := (List.mem_map (f:=fun q : ℕ×Bool=>((false,q.1),q.2))).mp he
          subst u
          exact (hTags false e).mpr he₀
        · obtain ⟨e,he₀,ee⟩ := (List.mem_map (f:=fun q : ℕ×Bool=>((true,q.1),q.2))).mp he
          subst u
          exact (hTags true e).mpr he₀
      exact fun u hu v hv=>hU u (hIncl u hu) v (hIncl v hv)
    obtain ⟨i,hi,j,hj,hip,_,hEq,hLoBits,hUx,hUy⟩ :=
      printedActualCorpus_paired_common_successor_donor S hc tag E Q parts A hA hT r q.1 t hq q.2 pa hR
        ht hlt p hs x y (fun s h=>hP s (h.trans hr)) par 0 lo ux uy (Fn false) (Fn true) hPar hCom hLo hJoint
    let I := fun b : Bool=>if b then j else i
    have hOB : ∀ e∈U,(Eq.mp (congrArg Shape.Entry hs) (C (z e.1.1) t e.1.2) : ℕ→Bool) (I e.1.1)=e.2 := by
      rintro ⟨⟨b,j'⟩,v'⟩ he
      cases b
      · exact hUx _ ((hTags false (j',v')).mp he)
      · exact hUy _ ((hTags true (j',v')).mp he)
    refine ⟨(F false).perm r i,hAvoid _ hi,
      (printedNormalize_Parent_iff S P k r (F false) false pa hNP w _).mpr hip,?_,?_,?_,hOutMove I hEq hOB⟩
    · intro h0
      exact (not_lt_of_ge (h0.le.trans (bot_le : (0 : Ordinal.{u})≤q.1.1)) q.2).elim
    · intro hl
      exact (Order.not_isSuccLimit_add_one q.1.1 (hq.symm ▸ hl)).elim
    · intro q' hq' e he
      have eq : q'=q.1 := occurrencePredUnique hq' hq
      subst q'
      have H := printedNormalize_bit_at_image S P k F (fun b=>C (z b)) false q.1 r hq i
        (((F false).perm q.1).symm e.1)
      rw [Equiv.apply_symm_apply,occurrenceReadRaw_bit P S k _ false r q hq _ _ pa hR] at H
      exact H.trans (hLoBits _ (List.mem_map_of_mem he))

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.normalized_commonPrefix_finite_trial


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 7900000

namespace PrintedConcretePairReadback
open PrintedPairedChronologicalBlueprint PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {A : List ℕ→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem normalized_commonPrefix_provides_scores
    (R : PrintedConcretePairReadback S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) k x y P F)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (hT : ∀ r ℓ (u v : PrintedRestrictionCode),u≠v→
      ∃ n,A (printedLookupKey tag r (n::ℓ) u)≠A (printedLookupKey tag r (n::ℓ) v))
    (parts : ℕ→Set ℕ)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word)
    {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
    (letT : let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
      PrintedPairedChronologicalBlueprint S P k (fun b=>(F b).map (C (if b then y else x))) B V)
    {n : ℕ} (s : letT.Stage n) (r : Rank a) (hr : r.1<k.1) (J : ℕ) :
    letT.PrefixTrial s r J := by
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
  let X := fun b : Bool=>(F b).map (C (if b then y else x))
  let z := (P.exactChartDiagram S k · letT.center)
  let w := s.packet.prospectiveParent P S k r false J
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  have Xcompat : P.PhysicalPairCompatible S k X := by
    have he : X=(fun b=>(F b).map (if b then C y else C x)) := by funext b; cases b <;> rfl
    rw [he]
    exact R.compatible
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
  obtain ⟨i,hi,hPar,hBase,hPath,hLow,hHigh⟩ := R.normalized_commonPrefix_finite_trial gap hP hT parts hA hPool
    r t hr ht w bw pw lower (fun q h=>s.lowerPorts_nodup z false q r h J) upper hUp N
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
      rw [←hX]
      exact P.nearby_chart_rawBit_agree_of_owners d q r h hr.le b false i i _ _
        (hOwn b false r hr i) (hOwn b false q hq _)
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

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.normalized_commonPrefix_provides_scores

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

private theorem concrete_terminalSuccessor_prepare_lower {L : LadderSystem.{u}} {a : Ordinal.{u}}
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
  let exactWord := probe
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
      apply List.mem_flatMap.mpr
      rcases List.mem_append.mp he with he|he
      · exact ⟨i,hi,List.mem_map.mpr ⟨e,he,rfl⟩⟩
      · exact ⟨j,hj,List.mem_map.mpr ⟨e,he,rfl⟩⟩
    have hjoint := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x exactWord
      (lower i).word (lower j).word mark marks ((moved i).trans (hProf.trans (moved j).symm))
    exact printedRenderedOutput_identifies_slot S hc E s x i j hLabel hjoint

private theorem concrete_normalized_terminal_successor_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent part N : ℕ) (W : List ℕ)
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
      (∃ m∈parts part, N≤m ∧ printedNumberedBodyAt S hc E r s x i=(m,W,[])) ∧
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
  let k := max N (used.sup id+1)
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
    exact (not_le_of_gt (Nat.lt_add_one _)) ((le_max_right N _).trans (hk.trans hle))
  refine ⟨i,hFresh,hi,⟨m,hm,(le_max_left N _).trans hk,hI⟩,?_⟩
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


private theorem concrete_reindex_bit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r s : Rank a)
    (F : Bool→RawReindexing (printedDiagramSpec S)) (z : Bool→Diagram (printedDiagramSpec S))
    (b : Bool) (h : r.1+1=s.1) (i j : ℕ) :
    occurrenceReadRaw P S k (fun b=>(F b).map (z b))
       (.bit b r s h ((F b).perm s i) ((F b).perm r j))=
      occurrenceReadRaw P S k z (.bit b r s h i j) :=
  congrArg (fun b : PrintedPairFibre=>b.2.2)
    (P.normalizedOccurrenceRead_reindex S k z F (.bit b r s h i j))

/-- The actual normalized concrete corpus admits every one-sided ordinary
successor trial, including a final successor with no upper observation. -/
theorem printedConcreteNormalized_sideSuccessorExtension {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (P : PairWindowSpec) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S))
    (F : Bool→RawReindexing (printedDiagramSpec S)) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    PrintedSideOrdinarySuccessorExtension S P k (fun b=>(F b).map (C (z b)))
      (PrintedPairedChronologicalBlueprint.IdPair (S:=S)) := by
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
  change PrintedSideOrdinarySuccessorExtension S P k (fun b=>(F b).map (C (z b)))
    (PrintedPairedChronologicalBlueprint.IdPair (S:=S))
  intro b q r hr _ _ w lower upper hLower hUpper N
  let g := F b
  obtain ⟨p,hlt,hs⟩ := shape_at_successor hr ((printedDiagramSpec S).shape r)
  have hp : parentSpec ((printedDiagramSpec S).shape r)=p := by rw [hs]; rfl
  let par := printedMotionParent g.inverse p ((scheduleNode S r).physicalParentCode w)
  let V := N.image (g.perm r).symm
  let lo := lower.map (fun e=>((g.perm q).symm e.1,e.2))
  have hLo : (lo.map Prod.fst).Nodup := by
    change ((lower.map _).map Prod.fst).Nodup
    simpa only [List.map_map,Function.comp_def] using hLower.map (g.perm q).symm.injective
  suffices ∃ i∉V, printedHasParent (D:=printedDiagramSpec S) p par i ∧
      (∀ e∈lo, (Eq.mp (congrArg Shape.Entry hs) (C (z b) r i) : ℕ→Bool) e.1=e.2) ∧
      (∀ t ht,∀ e∈upper t ht,
        occurrenceReadRaw P S k (fun b=>C (z b))
          (.bit b r t ht ((g.perm t).symm e.1) i)=e.2) by
    obtain ⟨i,hi,hPar,hLow,hOut⟩ := this
    have hAvoid : g.perm r i∉N := by
      intro e
      exact hi ((Equiv.symm_apply_apply _ i) ▸ Finset.mem_image_of_mem _ e)
    refine ⟨g.perm r i,hAvoid,(printedNormalize_Parent_iff S P k r g b p hp w i).mpr hPar,?_,?_⟩
    · intro e he
      have H := concrete_reindex_bit S P k q r F (fun b=>C (z b)) b hr i ((g.perm q).symm e.1)
      change occurrenceReadRaw P S k _ (.bit b q r hr (g.perm r i) (g.perm q ((g.perm q).symm e.1)))=_ at H
      rw [Equiv.apply_symm_apply,occurrenceReadRaw_bit P S k _ b r ⟨q,hlt⟩ hr _ _ p hs] at H
      exact H.trans (hLow _ (List.mem_map_of_mem he))
    · intro t ht e he
      have H := concrete_reindex_bit S P k r t F (fun b=>C (z b)) b ht ((g.perm t).symm e.1) i
      change occurrenceReadRaw P S k _ (.bit b r t ht (g.perm t ((g.perm t).symm e.1)) (g.perm r i))=_ at H
      rw [Equiv.apply_symm_apply] at H
      exact H.trans (hOut t ht e he)
  by_cases ht : ∃ t : Rank a,r.1+1=t.1
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨p',htl,hts⟩ := shape_at_successor ht ((printedDiagramSpec S).shape t)
    let u := (upper t ht).map (fun e=>((g.perm t).symm e.1,e.2))
    have hu : (u.map Prod.fst).Nodup := by
      change (((upper t ht).map _).map Prod.fst).Nodup
      simpa only [List.map_map,Function.comp_def] using
        (hUpper t ht).map (g.perm t).symm.injective
    obtain ⟨i,hi,hPar,_,hLow,hOut⟩ :=
      printedActualCorpus_ordinary_successor_donor S hc tag E Q parts A hA r q t hr hlt p hs
        ht htl p' hts (z b) par 0 lo u V hLo hu
    refine ⟨i,hi,hPar,hLow,?_⟩
    intro t' ht' e he
    have eq : t'=t := Subtype.ext (ht'.symm.trans ht)
    subst t'
    rw [occurrenceReadRaw_bit P S k _ b t ⟨r,htl⟩ ht _ _ p' hts]
    exact hOut _ (List.mem_map_of_mem he)
  · obtain ⟨W,hW,hKeys⟩ := concrete_terminalSuccessor_prepare_lower S hc E q r hr hlt p hs
      (z b) par (lo.map Prod.fst) hLo
    have hKeys' := hKeys
    rw [List.map_map] at hKeys'
    obtain ⟨i,hi,hPar,_,hLow⟩ :=
      concrete_normalized_terminal_successor_trial S hc tag E Q parts A hA r q hr hlt p hs
        (z b) par 0 0 W hW lo V hKeys'
    exact ⟨i,hi,hPar,hLow,fun t h=>False.elim (ht ⟨t,h⟩)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteNormalized_sideSuccessorExtension


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

namespace PrintedConcretePairReadback
open PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {A : List ℕ→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem normalized_ordinaryTrials_of_split
    (R : PrintedConcretePairReadback S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) k x y P F)
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (hT : ∀ r ℓ (u v : PrintedRestrictionCode),u≠v→
      ∃ n,A (printedLookupKey tag r (n::ℓ) u)≠A (printedLookupKey tag r (n::ℓ) v))
    (parts : ℕ→Set ℕ)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word)
    {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
    (U : let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
      PrintedPairedChronologicalBlueprint S P k (fun b=>(F b).map (C (if b then y else x))) B V)
    (sharedSplit : ∀ n : Fin U.order.length,∀ C : U.Stage n.1,∀ J : Bool→ℕ,
      (∀ b,(⟨b,k,J b⟩ : PrintedRawPairSource (a:=a))∈U.R) →
      (∀ b,P.splitCommonRaw S k b (J b)) →
      P.vertexOwner S k k false (J false)=P.vertexOwner S k k true (J true) →
      U.order.get n=PrintedChartSlotDemand.principal S P k ⟨false,k,J false⟩ → U.SharedSplitTrial C J)
    (privateSplit : ∀ n : Fin U.order.length,∀ C : U.Stage n.1,∀ b j m,
      (P.splitDigitRaw S k b j).1=Sum.inr m →
      (⟨b,k,j⟩ : PrintedRawPairSource (a:=a))∈U.R →
      U.order.get n=PrintedChartSlotDemand.principal S P k ⟨b,k,j⟩ → U.PrivateSplitTrial C b j) :
    U.LiteralOrdinaryTrials := by
  refine ⟨?_,sharedSplit,privateSplit,?_,?_⟩
  · intro _ C r hr j _ _
    exact R.normalized_commonPrefix_provides_scores gap hP hT parts hA hPool U C r hr j
  · exact printedConcreteNormalized_sideSuccessorExtension S hc tag E Q parts A hA P k
      (fun b=>if b then y else x) F
  · exact printedConcreteNormalized_sideLimitExtension S hc tag E Q parts A hA P k
      (fun b=>if b then y else x) F

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.normalized_ordinaryTrials_of_split
