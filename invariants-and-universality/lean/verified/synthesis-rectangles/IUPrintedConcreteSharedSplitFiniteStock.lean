import IUPrintedConcreteCommonTerminalRawSplitStock
import IUPrintedConcretePrivateRawSplitStock
import IUPrintedConcreteUnrestrictedFirstOwnerStock
import IUPrintedConcreteUnrestrictedSplitOwnerStock
import IUPrintedGenericEarlyPairedScoringStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 5600000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {A : List ℕ→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem normalized_sharedSplit_finite_trial
    (R : PrintedConcretePairReadback S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) k x y P F)
    (gap : PrintedWidthTwo (L:=L) a)
    (hT : ∀ r ℓ (u v : PrintedRestrictionCode),u≠v→
      ∃ n,A (printedLookupKey tag r (n::ℓ) u)≠A (printedLookupKey tag r (n::ℓ) v))
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (parts : ℕ→Set ℕ)
    (hA : ∀ i p k,PrintedTrialLegal p→∃ n∈parts i,k≤n∧∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (hPool : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B))
    SharedSplitFinitePrimitive (P:=P) (k:=k) (fun b=>(F b).map (C (if b then y else x))) := by
  intro C w bw pw lower hLower upper hUpper N
  let D := printedDiagramSpec S
  let Y := fun b : Bool=>if b then y else x
  let X := fun b : Bool=>(F b).map (C (Y b))
  let norm (i : Bool→ℕ) (b : Bool) := (F b).perm k (i b)
  let avoid (b : Bool) := N.image ((F b).perm k).symm
  let pp := parentSpec (D.shape k)
  let parent (b : Bool) := printedMotionParent (F b).inverse pp ((scheduleNode S k).physicalParentCode w)
  have place (i : Bool→ℕ) (hi : i false∉avoid false)
      (hP' : printedHasParent (D:=D) pp (parent false) (i false))
      (hEq : vertexEq D (C x) (C y) k (i false) (i true)) :
      norm i false∉N ∧ (∀ b,(actualPairRankPosition S P k k b (norm i b)).1=w) ∧
        (∃ m,∀ b,(P.splitDigitRaw S k b (norm i b)).1=Sum.inl m) := by
    have hh := R.sharedSplitDigit_of_original_vertexEq (norm i false) (norm i true)
      (by
        change vertexEq D (C x) (C y) k
          (((F false).perm k).symm ((F false).perm k (i false)))
          (((F true).perm k).symm ((F true).perm k (i true)))
        rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply])
    have hL := (printedNormalize_Parent_iff S P k k (F false) false pp rfl w (i false)).mpr hP'
    refine ⟨?_,?_,?_⟩
    · intro H
      have H' : ((F false).perm k).symm (norm i false)∈avoid false := Finset.mem_image_of_mem _ H
      apply hi
      simpa only [norm,Equiv.symm_apply_apply] using H'
    · intro b
      cases b
      · exact hL
      · exact hh.1.symm.trans hL
    · obtain ⟨m,h0,h1⟩ := hh.2
      exact ⟨m,fun b=>by cases b;exact h0;exact h1⟩
  let raw (t : Rank a) (e : (Bool×ℕ)×Bool) := ((e.1.1,((F e.1.1).perm t).symm e.1.2),e.2)
  let up (t : Rank a) (ht : k.1+1=t.1) := (upper t ht).map (raw t)
  let above (i : Bool→ℕ) : Prop := ∀ (t : Rank a) (ht : k.1+1=t.1) (e : (Bool×ℕ)×Bool), e∈upper t ht →
        occurrenceReadRaw P S k X (.bit e.1.1 k t ht e.1.2 (norm i e.1.1))=e.2
  have hNone (i) (h : ¬∃ t : Rank a,k.1+1=t.1) : above i := fun t ht=>False.elim (h ⟨t,ht⟩)
  have hUp (t : Rank a) (ht : k.1+1=t.1) (hlt : k.1<t.1) (p : Option (ParentSpec t))
      (hs : D.shape t=.successor ⟨k,hlt⟩ ht p) :
      ∀ e∈up t ht,∀ f∈up t ht,
        printedSharedSideKey S hc E t k ht hlt p hs x y e.1=
          printedSharedSideKey S hc E t k ht hlt p hs x y f.1→e.2=f.2 := by
    intro e he f hf h
    obtain ⟨e₀,he₀,rfl⟩ := List.mem_map.mp he
    obtain ⟨f₀,hf₀,rfl⟩ := List.mem_map.mp hf
    have keyEq (b : Bool) (i : ℕ) :
        printedSharedSideKey S hc E t k ht hlt p hs x y (b,i)=
          printedOriginalFirstKey S hc E t k ht hlt p hs x y b i := by cases b <;> rfl
    have heq : printedOriginalFirstKey S hc E t k ht hlt p hs x y e₀.1.1
          (((F e₀.1.1).perm t).symm e₀.1.2)=
        printedOriginalFirstKey S hc E t k ht hlt p hs x y f₀.1.1
          (((F f₀.1.1).perm t).symm f₀.1.2) := by
      simpa only [raw,keyEq] using h
    exact hUpper t ht e₀ he₀ f₀ hf₀
      ((R.unrestricted_firstOwner hT gap hP t ht.symm hlt p hs e₀.1.1 f₀.1.1 e₀.1.2 f₀.1.2).mpr heq)
  have hMove (i : Bool→ℕ) (t : Rank a) (ht : k.1+1=t.1) (hlt : k.1<t.1)
      (p : Option (ParentSpec t)) (hs : D.shape t=.successor ⟨k,hlt⟩ ht p)
      (H : ∀ e∈up t ht,(Eq.mp (congrArg Shape.Entry hs) (C (Y e.1.1) t e.1.2) : ℕ→Bool) (i e.1.1)=e.2) :
      above i := by
    intro s h e he
    have ee : s=t := Subtype.ext (h.symm.trans ht)
    subst s
    let b := e.1.1
    have E := printedNormalize_bit_at_image S P k F (fun b=>C (Y b)) b k t ht
      (((F b).perm t).symm e.1.2) (i b)
    rw [Equiv.apply_symm_apply,occurrenceReadRaw_bit P S k _ b t ⟨k,hlt⟩ ht _ _ p hs] at E
    exact E.trans (H _ (List.mem_map_of_mem he))
  cases hK : D.shape k with
  | base h0 =>
    have hp : pp=none := by unfold pp;rw [hK];rfl
    obtain ⟨part,hPart⟩ := hPool bw
    have H : ∃ i : Bool→ℕ, (∀ b,i b∉avoid b) ∧ vertexEq D (C x) (C y) k (i false) (i true) ∧
        (∀ b,Eq.mp (congrArg Shape.Entry hK) (C (Y b) k (i b))∈printedFiniteWordCylinder bw) ∧ above i := by
      by_cases ht : ∃ t : Rank a,k.1+1=t.1
      · obtain ⟨t,ht⟩ := ht
        obtain ⟨p,hlt,hs⟩ := shape_at_successor ht (D.shape t)
        obtain ⟨i,hi,hEq,hBase,_,hO⟩ := printedActualCorpus_paired_common_bottom_donor
          S hc tag E Q parts A hA k h0 hK t ht hlt p hs x y (up t ht) (hUp t ht hlt p hs) part _ hPart avoid
        exact ⟨i,hi,hEq,hBase,hMove i t ht hlt p hs hO⟩
      · obtain ⟨i,hi,hEq,hBase,_⟩ := printedActualCorpus_paired_common_terminal_bottom_donor
          S hc tag E Q parts A hA k h0 hK x y part _ hPart avoid
        exact ⟨i,hi,hEq,hBase,hNone i ht⟩
    obtain ⟨i,hi,hEq,hBase,hO⟩ := H
    obtain ⟨hv,hPa,hSh⟩ := place i (hi false) (by rw [hp];trivial) hEq
    refine ⟨norm i,hv,hPa,hSh,?_,?_,?_,hO⟩
    · intro b h0'
      rw [occurrenceReadRaw_base P S k _ b k h0' _ hK,(F b).cast_map_entry k _ hK]
      exact hBase b
    · intro b hl
      exact (hl.ne_bot h0).elim
    · intro q h
      exact (not_lt_of_ge (h0 ▸ bot_le) ((lt_add_one _).trans_eq h)).elim
  | limit hl _ _ =>
    let v : ℕ→ℕ := fun j=>pw[j]?.getD 0
    let old (b : Bool) := printedActualInitialPath S k hl (F b) v pw.length
    have hLen (b : Bool) : (old b).length=pw.length :=
      printedActualInitialPath_length S k hl (F b) v pw.length
    have hOldAgree (n : ℕ) (h₀ : n<(old false).length) (h₁ : n<(old true).length) :
        vertexEq D (C x) (C y) (scheduleLadder L k hl n).1
          (renderedFinitePrefixNode (old false) ⟨n,h₀⟩ (S.words k))
          (renderedFinitePrefixNode (old true) ⟨n,h₁⟩ (S.words k)) :=
      (R.original_prior_coordinates_iff _ (scheduleLadder L k hl n).2 _ _).mp
        ((printedActualInitialPath_reads S k hl (F false) v pw.length ⟨n,h₀⟩).trans
        (printedActualInitialPath_reads S k hl (F true) v pw.length ⟨n,h₁⟩).symm)
    have H : ∃ i : Bool→ℕ, (∀ b,i b∉avoid b) ∧ vertexEq D (C x) (C y) k (i false) (i true) ∧
        (∀ b n (hn : n<(old b).length),
          (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S k hl)) (C (Y b) k (i b)) : ℕ→ℕ) n=(old b)[n]'hn) ∧
        above i := by
      by_cases ht : ∃ t : Rank a,k.1+1=t.1
      · obtain ⟨t,ht⟩ := ht
        obtain ⟨p,hlt,hs⟩ := shape_at_successor ht (D.shape t)
        obtain ⟨i,hi,hEq,hPath,hO⟩ := printedActualCorpus_paired_common_limit_donor
          S hc tag E Q parts A hA hT k hl t ht hlt p hs x y hP old ((hLen false).trans (hLen true).symm)
            hOldAgree (up t ht) (hUp t ht hlt p hs) 0 avoid
        exact ⟨i,hi,hEq,hPath,hMove i t ht hlt p hs hO⟩
      · obtain ⟨i,hi,hEq,hPath⟩ := printedActualCorpus_paired_common_terminal_limit_donor
          S hc tag E Q parts A hA hT k hl x y hP old ((hLen false).trans (hLen true).symm) hOldAgree 0 avoid
        exact ⟨i,hi,hEq,hPath,hNone i ht⟩
    obtain ⟨i,hi,hEq,hPath,hO⟩ := H
    have hp : pp=none := by unfold pp;rw [hK];rfl
    obtain ⟨hv,hPa,hSh⟩ := place i (hi false) (by rw [hp];trivial) hEq
    refine ⟨norm i,hv,hPa,hSh,?_,?_,?_,hO⟩
    · intro b h0
      exact (hl.ne_bot h0).elim
    · intro b he n hn
      rw [occurrenceReadRaw_path P S k _ b k he _ _ _ (scheduleShape_limit S k hl)]
      exact concrete_normalized_limitPrefix_readback S k hl (F b) (C (Y b)) pw _ (hPath b) n hn
    · intro q h
      exact (Order.not_isSuccLimit_add_one q.1 (h.symm ▸ hl)).elim
  | successor q hq p =>
    have hp : pp=p := by unfold pp;rw [hK];rfl
    let par (b : Bool) := printedMotionParent (F b).inverse p ((scheduleNode S k).physicalParentCode w)
    let lo := (lower q.1 hq).map (fun e=>(((F false).perm q.1).symm e.1,e.2))
    have hLo : (lo.map Prod.fst).Nodup := by
      change (((lower q.1 hq).map _).map Prod.fst).Nodup
      simpa only [List.map_map,Function.comp_def] using (hLower q.1 hq).map ((F false).perm q.1).symm.injective
    have hPar : ∀ p₀,p=some p₀→vertexEq D (C x) (C y) p₀.rank.1 (par false) (par true) := by
      intro p₀ hP'
      apply (R.original_prior_coordinates_iff p₀.rank.1 p₀.rank.2 _ _).mp
      simp only [par,hP',printedMotionParent,RawReindexing.inverse,Equiv.apply_symm_apply]
    have hCom : ∀ u∈lo,∀ e∈(renderedPrintedOutput S hc E x q.1 u.1).word,e∈PrintedSharedNamesLeft D x y q.1 := by
      intro _ _ e _
      exact printedNameCounterpart_below_prefix D hP q.2 e
    have H : ∃ i : Bool→ℕ, i false∉avoid false ∧ vertexEq D (C x) (C y) k (i false) (i true) ∧
        printedHasParent (D:=D) p (par false) (i false) ∧
        (∀ e∈lo,(Eq.mp (congrArg Shape.Entry hK) (C x k (i false)) : ℕ→Bool) e.1=e.2) ∧ above i := by
      by_cases ht : ∃ t : Rank a,k.1+1=t.1
      · obtain ⟨t,ht⟩ := ht
        obtain ⟨p',hlt,hs⟩ := shape_at_successor ht (D.shape t)
        let U := up t ht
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
              · cases hEq;exact hMem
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
              · cases hEq;exact hMem
        have hIncl (e : (Bool×ℕ)×Bool) (he : e∈
            (ux.map (fun q=>((false,q.1),q.2)))++(uy.map (fun q=>((true,q.1),q.2)))) : e∈U := by
          rcases List.mem_append.mp he with he|he
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
            exact (hTags false v).mpr hv
          · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
            exact (hTags true v).mpr hv
        obtain ⟨i,hi,j,_,hip,_,hEq,hL,hUX,hUY⟩ := printedActualCorpus_paired_common_successor_donor
          S hc tag E Q parts A hA hT k q.1 t hq q.2 p hK ht hlt p' hs x y hP par 0 lo ux uy
            (avoid false) (avoid true) hPar hCom hLo (fun e he f hf=>hUp t ht hlt p' hs e (hIncl e he) f (hIncl f hf))
        let I := fun b : Bool=>if b then j else i
        have hO : ∀ e∈U,(Eq.mp (congrArg Shape.Entry hs) (C (Y e.1.1) t e.1.2) : ℕ→Bool) (I e.1.1)=e.2 := by
          rintro ⟨⟨b,z⟩,c⟩ he
          cases b
          · exact hUX _ ((hTags false (z,c)).mp he)
          · exact hUY _ ((hTags true (z,c)).mp he)
        exact ⟨I,hi,hEq,hip,hL,hMove I t ht hlt p' hs hO⟩
      · obtain ⟨i,hi,j,_,hip,_,hEq,hL⟩ := printedActualCorpus_paired_common_terminal_successor_donor
          S hc tag E Q parts A hA hT k q.1 hq q.2 p hK x y hP par 0 lo (avoid false) (avoid true) hPar hCom hLo
        let I := fun b : Bool=>if b then j else i
        exact ⟨I,hi,hEq,hip,hL,hNone I ht⟩
    obtain ⟨i,hi,hEq,hPa,hL,hO⟩ := H
    obtain ⟨hv,hPa',hSh⟩ := place i hi (by dsimp only [parent,par] at hPa ⊢;rw [hp];exact hPa) hEq
    refine ⟨norm i,hv,hPa',hSh,?_,?_,?_,hO⟩
    · intro b h0
      exact (not_lt_zero (q.2.trans_eq h0)).elim
    · intro b hl
      exact (Order.not_isSuccLimit_add_one q.1.1 (hq.symm ▸ hl)).elim
    · intro q' hq' e he
      have eq : q'=q.1 := occurrencePredUnique hq' hq
      subst q'
      have H := printedNormalize_bit_at_image S P k F (fun b=>C (Y b)) false q.1 k hq (i false)
        (((F false).perm q.1).symm e.1)
      rw [Equiv.apply_symm_apply,occurrenceReadRaw_bit P S k _ false k q hq _ _ p hK] at H
      exact H.trans (hL _ (List.mem_map_of_mem he))

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.normalized_sharedSplit_finite_trial
