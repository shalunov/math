import IUPrintedLimitTransferSourcePathReadoutStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 5900000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} (put : Rank b ↪o Rank c)

def arrowPadRef {r : Rank b} (p : PlacementReference r) : PlacementReference (put r) :=
  (⟨put p.1.1,put.strictMono p.1.2⟩,p.2)

def arrowPadRecord {r : Rank b} (P : PlacementRecord r) : PlacementRecord (put r) :=
  (P.1,P.2.map (arrowPadRef put))

theorem arrowPadRef_injective {r : Rank b} : Injective (arrowPadRef put (r:=r)) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact put.injective (congrArg (fun a : PlacementReference (put r)=>a.1.1) h)
  · exact congrArg (fun a : PlacementReference (put r)=>a.2) h

def arrowPadImageRow (x : RawPlacementPresentation b) (r : Rank b) (i : ℕ) :
    DecorationRow (put r) :=
  fun P=>decide (∃ Q : PlacementRecord r,x r i Q=true ∧ arrowPadRecord put Q=P)

def arrowPad (x : RawPlacementPresentation b) : RawPlacementPresentation c :=
  fun t i=>if h : t∈range put then
    h.choose_spec ▸ arrowPadImageRow put x h.choose i
  else singletonChunk (0,[])

theorem arrowPad_at (x : RawPlacementPresentation b) (r : Rank b) (i : ℕ) :
    arrowPad put x (put r) i=arrowPadImageRow put x r i := by
  have h := mem_range_self (f:=put) r
  rw [arrowPad,dite_eq_left h]
  have key (q : Rank b) (hq : put q=put r) :
      (hq ▸ arrowPadImageRow put x q i)=arrowPadImageRow put x r i := by
    have he := put.injective hq
    subst q
    rfl
  exact key h.choose h.choose_spec

theorem arrowPad_off (x : RawPlacementPresentation b) (t : Rank c) (i : ℕ)
    (h : t∉range put) : arrowPad put x t i=singletonChunk (0,[]) := by
  simp [arrowPad,h]

theorem arrowPad_measurable [Countable (Rank b)] : Measurable (arrowPad put) := by
  refine Measurable.of_eval fun q=>Measurable.of_eval fun i=>Measurable.of_eval fun P=>?_
  by_cases h : q∈range put
  · obtain ⟨r,rfl⟩ := h
    simp only [arrowPad_at,arrowPadImageRow]
    apply measurable_decide_row
    refine measurableSet_exists_countable_readout _ fun Q=>?_
    exact measurableSet_readout_and_constant (fun x : RawPlacementPresentation b=>x r i Q=true) _
      (raw_record_read_measurable measurable_id r i Q)
  · simp only [arrowPad_off _ _ _ _ h]
    exact measurable_const

theorem arrowPadRecord_matches {x y : RawPlacementPresentation b} {X Y : RawPlacementPresentation c}
    (r : Rank b) (h : ∀ (q : Before r) i j,placementLetterEq X Y (put q.1) i j↔
      placementLetterEq x y q.1 i j) (P Q : PlacementRecord r) :
    PlacementRecord.Match (fun q=>placementLetterEq X Y q.1) (arrowPadRecord put P) (arrowPadRecord put Q) ↔
      PlacementRecord.Match (fun q=>placementLetterEq x y q.1) P Q := by
  unfold PlacementRecord.Match arrowPadRecord
  simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply and_congr_right'
  have hp (p q : PlacementReference r) :
      PlacementReference.Match (fun t=>placementLetterEq X Y t.1) (arrowPadRef put p) (arrowPadRef put q) ↔
      PlacementReference.Match (fun t=>placementLetterEq x y t.1) p q := by
    exact and_congr ⟨fun h=>Subtype.ext (put.injective (congrArg Subtype.val h)),
      congrArg (fun p : Before r=> (⟨put p.1,put.strictMono p.2⟩ : Before (put r)))⟩ (h p.1 p.2 q.2)
  exact ⟨fun h=>h.imp fun p q h=>(hp p q).mp h,fun h=>h.imp fun p q h=>(hp p q).mpr h⟩

theorem arrowPad_letter (x y : RawPlacementPresentation b) :
    ∀ (r : Rank b) i j,placementLetterEq (arrowPad put x) (arrowPad put y) (put r) i j ↔
      placementLetterEq x y r i j := by
  intro r
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i j
    rw [placementLetterEq_unfold,placementLetterEq_unfold,arrowPad_at,arrowPad_at]
    simp only [PlacementRecord.Mutual,arrowPadImageRow,decide_eq_true_eq]
    let X := arrowPad put x
    let Y := arrowPad put y
    let cmp := arrowPadRecord_matches put (x:=x) (y:=y) (X:=X) (Y:=Y) r (fun q=>ih q.1 q.2)
    constructor
    · rintro ⟨h,k⟩
      constructor
      · intro P hp
        obtain ⟨W,⟨Q,hQ,rfl⟩,hW⟩ := h (arrowPadRecord put P) ⟨P,hp,rfl⟩
        exact ⟨Q,hQ,(cmp P Q).mp hW⟩
      · intro Q hq
        obtain ⟨W,⟨P,hP,rfl⟩,hW⟩ := k (arrowPadRecord put Q) ⟨Q,hq,rfl⟩
        exact ⟨P,hP,(cmp P Q).mp hW⟩
    · rintro ⟨h,k⟩
      constructor
      · rintro W ⟨P,hP,rfl⟩
        obtain ⟨Q,hQ,hPQ⟩ := h P hP
        exact ⟨_,⟨Q,hQ,rfl⟩,(cmp P Q).mpr hPQ⟩
      · rintro W ⟨Q,hQ,rfl⟩
        obtain ⟨P,hP,hPQ⟩ := k Q hQ
        exact ⟨_,⟨P,hP,rfl⟩,(cmp P Q).mpr hPQ⟩

theorem arrowPad_roster_at (x y : RawPlacementPresentation b) (r : Rank b) :
    PlacementRosterLe (arrowPad put x) (arrowPad put y) (put r) ↔ PlacementRosterLe x y r := by
  simp only [PlacementRosterLe,arrowPad_letter]

theorem arrowPad_roster_off (x y : RawPlacementPresentation b) (r : Rank c) (hr : r∉range put) :
    PlacementRosterLe (arrowPad put x) (arrowPad put y) r := by
  intro i
  refine ⟨i,?_⟩
  rw [placementLetterEq_unfold,arrowPad_off put x r i hr,arrowPad_off put y r i hr]
  exact (headerChunk_comparison _ _ _).mpr rfl

theorem arrowPad_eq (x y : RawPlacementPresentation b) :
    PlacementEq x y↔PlacementEq (arrowPad put x) (arrowPad put y) := by
  constructor
  · intro h r
    by_cases hr : r∈range put
    · obtain ⟨q,rfl⟩ := hr
      exact ⟨(arrowPad_roster_at put x y q).mpr (h q).1,(arrowPad_roster_at put y x q).mpr (h q).2⟩
    · exact ⟨arrowPad_roster_off put x y r hr,arrowPad_roster_off put y x r hr⟩
  · intro h q
    exact ⟨(arrowPad_roster_at put x y q).mp (h (put q)).1,(arrowPad_roster_at put y x q).mp (h (put q)).2⟩

theorem arrowPad_first (x y : RawPlacementPresentation b) (t : Rank c)
    (h : PlacementFirstDifference (arrowPad put x) (arrowPad put y) t) :
    ∃ r,put r=t ∧ PlacementFirstDifference x y r := by
  by_cases ht : t∈range put
  · obtain ⟨r,rfl⟩ := ht
    exact ⟨r,rfl,fun q hq=>⟨(arrowPad_roster_at put x y q).mp (h.1 (put q) (put.strictMono hq)).1,
      (arrowPad_roster_at put y x q).mp (h.1 (put q) (put.strictMono hq)).2⟩,
      fun hn=>h.2 ⟨(arrowPad_roster_at put x y r).mpr hn.1,(arrowPad_roster_at put y x r).mpr hn.2⟩⟩
  · exact False.elim (h.2 ⟨arrowPad_roster_off put x y t ht,arrowPad_roster_off put y x t ht⟩)

theorem arrowPad_paths_present (r : Rank b) (schema : ℕ→ℕ→Option (Before r))
    {H : Set (RawPlacementPresentation b)} (h : SourceUsesTypedPaths schema H) :
    SourceUsesTypedPaths (fun k n=>(schema k n).map
      (fun q=> (⟨put q.1,put.strictMono q.2⟩ : Before (put r)))) (arrowPad put '' H) := by
  rintro _ ⟨x,hx,rfl⟩ i
  obtain ⟨w,hw⟩ := h x hx i
  refine ⟨w,fun P=>?_⟩
  rw [arrowPad_at]
  simp only [arrowPadImageRow,decide_eq_true_eq]
  let V : PlacementWord (put r) :=
    (w.type,transferTypedTerm (fun k n=>(schema k n).map
      (fun q=> (⟨put q.1,put.strictMono q.2⟩ : Before (put r)))) w)
  have hTerm (n : ℕ) : (transferTypedTerm (fun k n=>(schema k n).map
        (fun q=> (⟨put q.1,put.strictMono q.2⟩ : Before (put r)))) w n) =
      (transferTypedTerm schema w n).map (arrowPadRef put) := by
    unfold transferTypedTerm
    cases hs : schema w.type n <;> simp only [hs,Option.map_none,Option.map_some,arrowPadRef]
  have hTermV (n : ℕ) : V.2 n=(transferTypedTerm schema w n).map (arrowPadRef put) := hTerm n
  change (∃ Q,x r i Q=true ∧ arrowPadRecord put Q=P) ↔ V.asRecords P
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    rcases (hw Q).mp hQ with ⟨hTag,hList⟩|⟨n,q,hq,hTag,hList⟩
    · exact Or.inl ⟨hTag,by simp [arrowPadRecord,hList]⟩
    · refine Or.inr ⟨n,arrowPadRef put q,?_,hTag,by simp [arrowPadRecord,hList]⟩
      change transferTypedTerm schema w n=some q at hq
      rw [hTermV,hq]
      rfl
  · rintro (⟨hTag,hList⟩|⟨n,q,hq,hTag,hList⟩)
    · refine ⟨(2*w.type,[]),(hw _).mpr (Or.inl ⟨rfl,rfl⟩),Prod.ext hTag.symm ?_⟩
      exact hList.symm
    · rw [hTermV] at hq
      cases hm : transferTypedTerm schema w n with
      | none=>simp [hm] at hq
      | some u=>
        have he : arrowPadRef put u=q := Option.some.inj (by simpa only [hm,Option.map_some] using hq)
        refine ⟨(2*n+1,[u]),(hw _).mpr (Or.inr ⟨n,u,hm,rfl,rfl⟩),Prod.ext hTag.symm ?_⟩
        exact (congrArg (fun z=>[z]) he).trans hList.symm

theorem arrowPad_paths_blank (t : Rank c) (ht : t∉range put) (H : Set (RawPlacementPresentation b)) :
    SourceUsesTypedPaths (lam:=t) (fun _ _=>none) (arrowPad put '' H) := by
  rintro _ ⟨x,_,rfl⟩ i
  refine ⟨⟨0,fun _=>0⟩,fun P=>?_⟩
  rw [arrowPad_off _ _ _ _ ht]
  simp only [singletonChunk,decide_eq_true_eq,PlacementWord.asRecords,transferTypedTerm,Option.map_none,
    reduceCtorEq,false_and,exists_false,or_false,Nat.mul_zero]
  exact ⟨fun h=>⟨(congrArg Prod.fst h),(congrArg Prod.snd h)⟩,fun h=>Prod.ext h.1 h.2⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.arrowPad_first
