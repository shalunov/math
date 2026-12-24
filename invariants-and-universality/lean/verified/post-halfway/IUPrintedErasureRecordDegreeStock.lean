import IUPrintedErasureBoundedRecordDegreeStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
variable {b : Ordinal.{u}} {r : Rank b}

def recordBound (q : Before r) (P : PlacementRecord r) : Prop := ∀ p∈P.2,p.1≤q

abbrev InputLetter (b : Ordinal.{u}) := RawPlacementPresentation b×ℕ

def boundedComparison (q : Before r) (x y : InputLetter b) : Prop :=
  let V := fun p : Before r=>placementLetterEq x.1 y.1 p.1
  (∀ P : PlacementRecord r,recordBound q P→x.1 r x.2 P=true →
    ∃ Q : PlacementRecord r,recordBound q Q ∧ y.1 r y.2 Q=true ∧ PlacementRecord.Match V P Q) ∧
  (∀ Q : PlacementRecord r,recordBound q Q→y.1 r y.2 Q=true →
    ∃ P : PlacementRecord r,recordBound q P ∧ x.1 r x.2 P=true ∧ PlacementRecord.Match V P Q)

theorem record_match_preserves_bound (q : Before r) {V : ∀ _p : Before r,ℕ→ℕ→Prop}
    {P Q : PlacementRecord r} (h : PlacementRecord.Match V P Q) :
    recordBound q P ↔ recordBound q Q := by
  have aux {l m : List (PlacementReference r)}
      (h : List.Forall₂ (PlacementReference.Match V) l m) :
      (∀ p∈l,p.1≤q)↔(∀ t∈m,t.1≤q) := by
    induction h with
    | nil => rfl
    | cons hP _ ih =>
      simp only [List.forall_mem_cons]
      exact and_congr (hP.1 ▸ Iff.rfl) ih
  exact aux h.2

theorem someBound_or_empty (P : PlacementRecord r) :
    P.2=[] ∨ ∃ q : Before r,recordBound q P := by
  have aux (l : List (PlacementReference r)) : l=[] ∨ ∃ q : Before r,∀ p∈l,p.1≤q := by
    induction l with
    | nil => exact Or.inl rfl
    | cons p l ih =>
      rcases ih with rfl|⟨q,hq⟩
      · exact Or.inr ⟨p.1,by simp⟩
      · exact Or.inr ⟨max p.1 q,fun v hv=>by
          rcases List.mem_cons.mp hv with rfl|ht
          · exact le_max_left _ _
          · exact (hq _ ht).trans (le_max_right _ _)⟩
  exact aux P.2

def emptyRecordComparison (r : Rank b) (x y : InputLetter b) : Prop :=
  ∀ n : ℕ,x.1 r x.2 (n,[])=y.1 r y.2 (n,[])

theorem noArguments_eq_of_matches {V : ∀ _p : Before r,ℕ→ℕ→Prop}
    {P Q : PlacementRecord r} (h : PlacementRecord.Match V P Q) (e : P.2=[]) : P=Q := by
  have hN : Q.2=[] := List.length_eq_zero_iff.mp (by simpa only [e,List.length_nil] using h.2.length_eq.symm)
  exact Prod.ext h.1 (e.trans hN.symm)

theorem letterEq_iff_empty_and_bounded (x y : InputLetter b) (r : Rank b) :
    placementLetterEq x.1 y.1 r x.2 y.2 ↔
      emptyRecordComparison r x y ∧ ∀ q : Before r,boundedComparison q x y := by
  rw [placementLetterEq_unfold]
  constructor
  · intro h
    constructor
    · intro n
      rw [Bool.eq_iff_iff]
      constructor
      · intro hN
        obtain ⟨Q,hQ,hM⟩ := h.1 (n,[]) hN
        rwa [← noArguments_eq_of_matches hM rfl] at hQ
      · intro hN
        obtain ⟨P,hP,hM⟩ := h.2 (n,[]) hN
        have he := noArguments_eq_of_matches
          (recordMatch_flip (fun q i j=>letterEq_flip x.1 y.1 q.1 i j) hM) rfl
        rwa [←he] at hP
    · intro q
      exact ⟨fun P hP hp=>by
        obtain ⟨Q,hQ,hM⟩ := h.1 P hp
        exact ⟨Q,(record_match_preserves_bound q hM).mp hP,hQ,hM⟩,
        fun Q hQ hq=>by
          obtain ⟨P,hP,hM⟩ := h.2 Q hq
          exact ⟨P,(record_match_preserves_bound q hM).mpr hQ,hP,hM⟩⟩
  · rintro ⟨empty,all⟩
    constructor
    · intro P hP
      rcases someBound_or_empty P with hp|⟨q,hq⟩
      · obtain ⟨n,l⟩ := P
        change l=[] at hp
        subst l
        exact ⟨(n,[]),empty n ▸ hP,rfl,List.Forall₂.nil⟩
      · obtain ⟨Q,_,hQ,hM⟩ := (all q).1 P hq hP
        exact ⟨Q,hQ,hM⟩
    · intro Q hQ
      rcases someBound_or_empty Q with hq|⟨q,hq⟩
      · obtain ⟨n,l⟩ := Q
        change l=[] at hq
        subst l
        exact ⟨(n,[]),(empty n).symm ▸ hQ,rfl,List.Forall₂.nil⟩
      · obtain ⟨P,_,hP,hM⟩ := (all q).2 Q hq hQ
        exact ⟨P,hP,hM⟩

theorem readsEmptyRecords (r : Rank b) : Reads (emptyRecordComparison r) Cantor := by
  let f (z : InputLetter b) (n : ℕ) := z.1 r z.2 (n,[])
  have hf : Measurable f := Measurable.of_eval fun n=>by
    have H (i : ℕ) :
        Measurable (fun x : RawPlacementPresentation b=>x r i (n,[])) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp (measurable_pi_apply r))
    exact measurable_from_prod_countable_left H
  exact ⟨f,hf,fun x y=>⟨fun h=>funext h,congrFun⟩⟩

variable [Countable (Rank b)]

theorem readsBoundedComparison (L : LadderSystem.{u}) (q : Before r)
    (hRec : ∀ s : Before r,Reads (fun a z : InputLetter b=>
      placementLetterEq a.1 z.1 s.1 a.2 z.2) (FS L s.1.1)) :
    Reads (boundedComparison q) (FS L (q.1.1+1)) := by
  let U := {P : PlacementRecord r // recordBound q P}
  let : Nonempty U := ⟨⟨(0,[]),by simp [recordBound]⟩⟩
  obtain ⟨P,hP⟩ := exists_surjective_nat U
  let E (a z : InputLetter b×ℕ) :=
    PlacementRecord.Match (fun k=>placementLetterEq a.1.1 z.1.1 k.1) (P a.2).1 (P z.2).1
  let v (a : InputLetter b) (n : ℕ) := a.1 r a.2 (P n).1
  have hMeas (n : ℕ) : Measurable (v · n) := by
    have H (i : ℕ) :
        Measurable (fun x : RawPlacementPresentation b=>x r i (P n).1) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply i).comp (measurable_pi_apply r))
    exact measurable_from_prod_countable_left H
  have hRead : Reads E (FS L q.1.1) :=
    readsBoundedRecord L q (fun n=>(P n).1) (fun n=>(P n).2) hRec
  rw [fs_add_one]
  refine (readsRow (fsTags L q.1.1) hRead v hMeas).congr fun x y=>?_ 
  constructor
  · intro h
    exact ⟨fun p hp hpx=>by
      obtain ⟨i,hi⟩ := hP ⟨p,hp⟩
      have he := congrArg Subtype.val hi
      obtain ⟨j,hj,hM⟩ := h.1 i (by simpa only [v,he] using hpx)
      exact ⟨(P j).1,(P j).2,hj,by simpa only [E,he] using hM⟩,
      fun p hp hpy=>by
        obtain ⟨j,hj⟩ := hP ⟨p,hp⟩
        have he := congrArg Subtype.val hj
        obtain ⟨i,hi,hM⟩ := h.2 j (by simpa only [v,he] using hpy)
        exact ⟨(P i).1,(P i).2,hi,by simpa only [E,he] using hM⟩⟩
  · intro h
    exact ⟨fun i hi=>by
      obtain ⟨p,hp,hpx,hM⟩ := h.1 (P i).1 (P i).2 hi
      obtain ⟨j,hj⟩ := hP ⟨p,hp⟩
      have he := congrArg Subtype.val hj
      exact ⟨j,by simpa only [v,he] using hpx,by simpa only [E,he] using hM⟩,
      fun j hj=>by
        obtain ⟨p,hp,hpy,hM⟩ := h.2 (P j).1 (P j).2 hj
        obtain ⟨i,hi⟩ := hP ⟨p,hp⟩
        have he := congrArg Subtype.val hi
        exact ⟨i,by simpa only [v,he] using hpy,by simpa only [E,he] using hM⟩⟩

theorem readsGeneralRecordLetter (L : LadderSystem.{u}) (r : Rank b) :
    Reads (fun x y : InputLetter b=>placementLetterEq x.1 y.1 r x.2 y.2) (FS L r.1) := by
  induction r using (placementRankWF b).induction with
  | h r ih =>
    have hc : Countable (Iio r.1) := countableOrdinalDown (inferInstanceAs (Countable (Rank b))) r.2.le
    have single (q : Before r) : Reads (boundedComparison q) (FS L r.1) :=
      (readsBoundedComparison L q (fun s=>ih s.1 s.2)).trans
        (fsMono L r.1 hc (q.1.1+1) (by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt q.2))
    have all := readsCountableSame _ (fsAbsorbs L r.1) boundedComparison single
    have empty := (readsEmptyRecords r).trans (by rw [←fs_zero L]; exact fsMono L r.1 hc 0 zero_le)
    exact (readsPair _ (fsAbsorbs L r.1) _ _ empty all).congr
      (fun x y=>(letterEq_iff_empty_and_bounded x y r).symm)

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.readsGeneralRecordLetter
