import IUPrintedConcretePrivateRawSplitStock
import IUPrintedConcreteNormalizedOrdinaryStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
namespace PrintedConcretePairReadback
open PrintedActualChartFiniteState PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {A : List ℕ→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem normalized_privateSplit_finite_trial
    (R : PrintedConcretePairReadback S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) k x y P F)
    (hT : ∀ r ℓ (u v : PrintedRestrictionCode),u≠v→
      ∃ n,A (printedLookupKey tag r (n::ℓ) u)≠A (printedLookupKey tag r (n::ℓ) v))
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (parts : ℕ→Set ℕ)
    (hA : ∀ i p k,PrintedTrialLegal p→∃ n∈parts i,k≤n∧∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word)
    (b : Bool) (hb : P.privatePart b=true) (w : (scheduleNode S k).physicalParent)
    (bw : List Bool) (pw : List ℕ)
    (lower : ∀ q : Rank a,q.1+1=k.1→List (ℕ×Bool))
    (upper : ∀ t : Rank a,k.1+1=t.1→List (ℕ×Bool))
    (hLo : ∀ q h,((lower q h).map Prod.fst).Nodup)
    (hHigh : ∀ t h,((upper t h).map Prod.fst).Nodup) (N : Finset ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    let X := fun b=>(F b).map (if b then C y else C x)
    ∃ i∉N, (actualPairRankPosition S P k k b i).1=w ∧
      (∃ m,(P.splitDigitRaw S k b i).1=Sum.inr m) ∧
      (∀ h0 : k.1=0,occurrenceReadRaw P S k X (.base b k h0 i)∈printedFiniteWordCylinder bw) ∧
      (∀ hl : IsSuccLimit k.1,∀ n (hn : n<pw.length),occurrenceReadRaw P S k X (.path b k hl i) n=pw[n]'hn) ∧
      (∀ q h,∀ p∈lower q h,occurrenceReadRaw P S k X (.bit b q k h i p.1)=p.2) ∧
      (∀ t h,∀ p∈upper t h,occurrenceReadRaw P S k X (.bit b k t h p.1 i)=p.2) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
  let X := fun b : Bool =>(F b).map (if b then C y else C x)
  let O := fun b : Bool =>if b then C y else C x
  let Y := if b then y else x
  let Y' := if b then x else y
  let g := F b
  let V := N.image (g.perm k).symm
  obtain ⟨d,hd⟩ := R.privateLetter b hb
  let p := parentSpec (D.shape k)
  let parent := printedMotionParent g.inverse p ((scheduleNode S k).physicalParentCode w)
  have H (i : ℕ) (hi : i∉V) (hp : printedHasParent (D:=D) p parent i)
      (hPrivate : ∃ e∈(renderedPrintedOutput S hc E Y k i).word,e∉PrintedSharedNamesLeft D Y Y' k) :
      g.perm k i∉N ∧ (actualPairRankPosition S P k k b (g.perm k i)).1=w ∧
        ∃ m,(P.splitDigitRaw S k b (g.perm k i)).1=Sum.inr m := by
    refine ⟨fun H=>hi ((Equiv.symm_apply_apply _ i) ▸ Finset.mem_image_of_mem _ H),
      (printedNormalize_Parent_iff S P k k g b p rfl w i).mpr hp,?_⟩
    have hn : ¬P.splitCommonRaw S k b (g.perm k i) := by
      intro hs
      obtain ⟨e,he,he'⟩ := hPrivate
      have hd := R.splitCommon_sharedWord hT hP b (g.perm k i) hs
      change ∀ f∈(renderedPrintedOutput S hc E Y k ((g.perm k).symm (g.perm k i))).word,
        f∈PrintedSharedNamesLeft D Y Y' k at hd
      rw [Equiv.symm_apply_apply] at hd
      exact he' (hd _ he)
    cases e : (P.splitDigitRaw S k b (g.perm k i)).1 with
    | inl m => exact (hn ⟨m,e⟩).elim
    | inr m => exact ⟨m,rfl⟩
  let upperRaw (t : Rank a) (h : k.1+1=t.1) :=
    (upper t h).map (fun v=>((g.perm t).symm v.1,v.2))
  have upperRaw_nd (t : Rank a) (h : k.1+1=t.1) : ((upperRaw t h).map Prod.fst).Nodup := by
    simpa only [upperRaw,List.map_map,Function.comp_def] using (hHigh t h).map (g.perm t).symm.injective
  let highAt (s : Rank a) (hs : k.1+1=s.1) : PrintedOriginalUpperTests S k :=
    some ⟨s,⟨⟨hs⟩,⟨upperRaw s hs,upperRaw_nd s hs⟩⟩⟩
  let high : PrintedOriginalUpperTests S k :=
    if ht : ∃ t : Rank a,k.1+1=t.1 then highAt ht.choose ht.choose_spec else none
  have hUpper (i : ℕ) (hu : high.holds (C Y) i) :
      ∀ t h,∀ e∈upper t h,occurrenceReadRaw P S k X (.bit b k t h e.1 (g.perm k i))=e.2 := by
    intro t ht e he
    obtain ⟨p,hlt,hShape⟩ := shape_at_successor ht (D.shape t)
    have hEx : ∃ t : Rank a,k.1+1=t.1 := ⟨t,ht⟩
    have et : hEx.choose=t := Subtype.ext (hEx.choose_spec.symm.trans ht)
    have hMove (s : Rank a) (hs : k.1+1=s.1) (es : s=t) : highAt s hs=highAt t ht := by subst s;rfl
    have eh₀ : high=highAt hEx.choose hEx.choose_spec := dite_eq_left hEx
    have eh : high=highAt t ht := eh₀.trans (hMove _ _ et)
    rw [eh] at hu
    have hu' := hu
    have D := (chosenUpperTests_holds ht hlt p hShape ⟨upperRaw t ht,upperRaw_nd t ht⟩ (C Y) i).mp hu'
      ((g.perm t).symm e.1,e.2) (List.mem_map_of_mem he)
    have B := printedNormalize_bit_at_image S P k F O b k t ht ((g.perm t).symm e.1) i
    change occurrenceReadRaw P S k X (.bit b k t ht (g.perm t ((g.perm t).symm e.1)) (g.perm k i))=_ at B
    rw [Equiv.apply_symm_apply] at B
    apply B.trans
    rw [occurrenceReadRaw_bit P S k O b t ⟨k,hlt⟩ ht _ _ p hShape]
    cases b <;> exact D
  cases e : D.shape k with
  | base ho =>
    obtain ⟨part,hPart⟩ := hPool bw
    obtain ⟨i,hi,hiBase,hiPrivate,hiHigh⟩ := printedActualCorpus_private_split_bottom_raw
      S hc tag E Q parts A hA k ho e Y Y' d hd part _ hPart high V
    have hp : p=none := by unfold p;rw [e];rfl
    obtain ⟨hn,hw,hPr⟩ := H i hi (by rw [hp];trivial) hiPrivate
    refine ⟨g.perm k i,hn,hw,hPr,?_,?_,?_,hUpper i hiHigh⟩
    · intro h0
      rw [occurrenceReadRaw_base P S k _ b k h0 _ e,g.cast_map_entry k _ e]
      cases b <;> exact hiBase
    · intro hl
      exact False.elim (hl.ne_zero ho)
    · intro q hr
      exact False.elim (not_lt_zero ((lt_add_one q.1).trans_eq (hr.trans ho)))
  | limit hl _ _ =>
    let old := printedActualInitialPath S k hl g (fun n=>pw[n]?.getD 0) pw.length
    obtain ⟨i,hi,hiPath,hiPrivate,hiHigh⟩ := printedActualCorpus_private_split_limit_raw
      S hc tag E Q parts A hA k hl Y Y' d hd 0 old high V
    have hp : p=none := by unfold p;rw [e];rfl
    obtain ⟨hn,hw,hPr⟩ := H i hi (by rw [hp];trivial) hiPrivate
    refine ⟨g.perm k i,hn,hw,hPr,fun h0=>(hl.ne_zero h0).elim,?_,?_,hUpper i hiHigh⟩
    · intro hn j hj
      rw [occurrenceReadRaw_path P S k _ b k hn _ _ _ (scheduleShape_limit S k hn)]
      have e' : X b=g.map (C Y) := by cases b <;> rfl
      change (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S k hn)) (X b k (g.perm k i)) : ℕ→ℕ) j=_
      rw [e']
      exact concrete_normalized_limitPrefix_readback S k hl g (C Y) pw i hiPath j hj
    · intro q hq
      exact False.elim (hl.succ_ne q.1 (by simpa only [Order.succ_eq_add_one] using hq))
  | successor q hs pp =>
    let low := (lower q.1 hs).map (fun v=>((g.perm q.1).symm v.1,v.2))
    have hLow : (low.map Prod.fst).Nodup := by
      simpa only [low,List.map_map,Function.comp_def] using (hLo q.1 hs).map (g.perm q.1).symm.injective
    have hp : p=pp := by unfold p;rw [e];rfl
    let parent' := printedMotionParent g.inverse pp ((scheduleNode S k).physicalParentCode w)
    obtain ⟨i,hi,hiParent,hiPrivate,hiLow,hiHigh⟩ := printedActualCorpus_private_split_successor_raw
      S hc tag E Q parts A hA k q.1 hs q.2 pp e Y Y' d hd parent' 0 low hLow high V
    have hPar : printedHasParent (D:=D) p parent i := by dsimp only [parent,parent'];rw [hp];exact hiParent
    obtain ⟨hn,hw,hPr⟩ := H i hi hPar hiPrivate
    refine ⟨g.perm k i,hn,hw,hPr,fun h0=>(not_lt_zero (q.2.trans_eq h0)).elim,?_,?_,hUpper i hiHigh⟩
    · intro hl
      exact False.elim (hl.succ_ne q.1.1 (by simpa only [Order.succ_eq_add_one] using hs))
    · intro s h' v hv
      have ez : s=q.1 := occurrencePredUnique h' hs
      subst s
      have B := printedNormalize_bit_at_image S P k F O b q.1 k hs i ((g.perm q.1).symm v.1)
      change occurrenceReadRaw P S k X (.bit b q.1 k hs (g.perm k i) (g.perm q.1 ((g.perm q.1).symm v.1)))=_ at B
      rw [Equiv.apply_symm_apply] at B
      apply B.trans
      rw [occurrenceReadRaw_bit P S k O b k q hs _ _ pp e]
      have H := hiLow ((g.perm q.1).symm v.1,v.2) (List.mem_map_of_mem hv)
      cases b <;> exact H


theorem normalized_privateSplit_provides_scores
    (R : PrintedConcretePairReadback S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) k x y P F)
    (hT : ∀ r ℓ (u v : PrintedRestrictionCode),u≠v→
      ∃ n,A (printedLookupKey tag r (n::ℓ) u)≠A (printedLookupKey tag r (n::ℓ) v))
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (parts : ℕ→Set ℕ)
    (hA : ∀ i p k,PrintedTrialLegal p→∃ n∈parts i,k≤n∧∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word)
    {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
    (T : let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
      PrintedPairedChronologicalBlueprint S P k (fun b=>(F b).map (C (if b then y else x))) B V)
    {n : ℕ} (s : T.Stage n) (b : Bool) (J m : ℕ) (hm : (P.splitDigitRaw S k b J).1=Sum.inr m) :
    T.PrivateSplitTrial s b J := by
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
  let X := fun b : Bool=>(F b).map (C (if b then y else x))
  let z := (P.exactChartDiagram S k · T.center)
  let w := s.packet.prospectiveParent P S k k b J
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  have hb : P.privatePart b=true := by
    have H := (P.splitDigitRaw S k b J).2
    rw [hm] at H
    exact H
  have xEq : X=(fun b=>(F b).map (if b then C y else C x)) := by funext b;cases b <;> rfl
  let lower (q : Rank a) (h : q.1+1=k.1) := s.lowerPorts z b q k h J
  let upper (t : Rank a) (h : k.1+1=t.1) := s.upperPorts z b k t h J
  let depth := ((T.W b).map PrintedRawFiniteRead.readSpan).foldr max 0
  have hBound (q : PrintedRawFiniteRead L S) (hq : q∈T.W b) : q.readSpan≤depth :=
    List.map_entry_le_foldMax _ _ _ hq
  let bw := if h0 : k.1=0 then completeTableauWord depth (occurrenceReadRaw P S k z (.base b k h0 J)) else []
  let pw := if hh : IsSuccLimit k.1 then completeTableauWord depth (s.actualSingleReferencePath T.center b k J hh) else []
  intro N
  obtain ⟨i,hi,hPar,hPr,hBase,hPath,hLow,hHigh⟩ := R.normalized_privateSplit_finite_trial hT hP parts hA hPool
    b hb w bw pw lower upper (fun q h=>s.lowerPorts_nodup z b q k h J)
      (fun t h=>s.upperPorts_nodup z b k t h J) N
  rw [←xEq] at hBase hPath hLow hHigh
  refine ⟨i,hi,hPar,hPr,⟨?_,?_,hLow,hHigh⟩⟩
  · intro h0 src j v hW
    have hb : occurrenceReadRaw P S k X (.base b k h0 i)∈
        printedFiniteWordCylinder (completeTableauWord depth (occurrenceReadRaw P S k z (.base b k h0 J))) := by
      simpa only [bw,dite_eq_left h0] using hBase h0
    have hj : j<depth := hBound (.base k h0 src J j v) hW
    exact (completeTableauWord_reads depth _ _ hb j hj).trans (T.centerReads b _ hW)
  · intro hh src m u j hW hj
    have hd : m+1≤depth := hBound (.path k hh src J m u j) hW
    have hp (q : Fin (m+1)) :
        occurrenceReadRaw P S k X (.path b k hh i) q.1=s.actualSingleReferencePath T.center b k J hh q.1 := by
      have ht' : q.1<pw.length := by simpa [pw,hh,completeTableauWord] using q.2.trans_le hd
      have hGet : pw[q.1]'ht'=s.actualSingleReferencePath T.center b k J hh q.1 := by
        have GR (e : pw=completeTableauWord depth (s.actualSingleReferencePath T.center b k J hh)) :
            pw[q.1]'ht'=s.actualSingleReferencePath T.center b k J hh q.1 := by
          revert ht'
          rw [e]
          exact fun h=>List.getElem_ofFn h
        exact GR (by simp [pw,hh])
      exact (hPath hh q.1 ht').trans hGet
    exact (congrArg (S.words k m) (funext hp)).trans
      (s.actualSingleReferencePath_matches hF T.center b k J hh m j hj (T.centerReads b _ hW))

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.normalized_privateSplit_finite_trial

#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.normalized_privateSplit_provides_scores
