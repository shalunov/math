import IUPrintedErasureRecordBorelStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
variable {b : Ordinal.{u}} {r : Rank b}

def listSlot (s : Before r) (l : List (PlacementReference r)) (n : ℕ) : Option ℕ :=
  match l[n]? with
  | none=>none
  | some p=> if p.1=s then some p.2 else none

def optionRel (E : ℕ→ℕ→Prop) : Option ℕ→Option ℕ→Prop
  | none,none=>True
  | some i,some j=>E i j
  | _,_=>False

theorem forall₂_slot_test {V : ∀ _q : Before r,ℕ→ℕ→Prop} (q : Before r)
    (l m : List (PlacementReference r))
    (hl : ∀ p∈l,p.1≤q) (hm : ∀ p∈m,p.1≤q) :
    List.Forall₂ (PlacementReference.Match V) l m ↔
      ∀ (s : Before r),s≤q→∀ n,optionRel (V s) (listSlot s l n) (listSlot s m n) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp [listSlot,optionRel]
    | cons p m =>
      constructor
      · intro h
        cases h
      · intro h
        have H := h p.1 (hm p List.mem_cons_self) 0
        simp [listSlot,optionRel] at H
  | cons p l ih =>
    cases m with
    | nil =>
      constructor
      · intro h
        cases h
      · intro h
        have H := h p.1 (hl p List.mem_cons_self) 0
        simp [listSlot,optionRel] at H
    | cons t m =>
      have H := ih m (fun p hp=>hl p (List.mem_cons_of_mem _ hp))
        (fun t ht=>hm t (List.mem_cons_of_mem _ ht))
      rw [List.forall₂_cons]
      constructor
      · rintro ⟨⟨e,he⟩,h⟩ s hs n
        cases n with
        | zero =>
          by_cases ep : p.1=s
          · have et := e.symm.trans ep
            simpa [listSlot,optionRel,ep,et] using (show V s p.2 t.2 from ep ▸ he)
          · have et : t.1≠s := fun h=>ep (e.trans h)
            simp [listSlot,optionRel,ep,et]
        | succ n => exact (H.mp h s hs n)
      · intro h
        have he := h p.1 (hl p List.mem_cons_self) 0
        have e : p.1=t.1 := by
          by_contra hn
          have ht : t.1≠p.1 := Ne.symm hn
          simp [listSlot,optionRel,ht] at he
        have hv : V p.1 p.2 t.2 := by simpa [listSlot,optionRel,e.symm] using he
        exact ⟨⟨e,hv⟩,H.mpr (fun s hs n=>h s hs (n+1))⟩

theorem readsOptionalOverNat {Z : Type v} [MeasurableSpace Z] {A : Code}
    {E : (Z×ℕ)→(Z×ℕ)→Prop} (T : Tags A) (hE : Reads E A) (j : ℕ→Option ℕ) :
    Reads (fun p q : Z×ℕ=>optionRel (fun i k=>E (p.1,i) (q.1,k)) (j p.2) (j q.2)) A := by
  obtain ⟨f,hf,h⟩ := hE
  let read (p : Z×ℕ) := if j p.2=none then T.tag 0 A.point else T.tag 1 (f (p.1,(j p.2).getD 0))
  have select : Measurable (fun p : Z×ℕ=>(j p.2).getD 0) :=
    (measurable_of_countable (fun n=>(j n).getD 0)).comp measurable_snd
  have none : MeasurableSet {p : Z×ℕ | j p.2=Option.none} := by
    let C : Set ℕ := {n | j n=Option.none}
    exact (C.to_countable.measurableSet).preimage measurable_snd
  refine ⟨read,Measurable.piecewise none measurable_const ((T.measurable 1).comp
    (hf.comp (measurable_fst.prodMk select))),?_⟩
  intro p q
  cases eP : j p.2 <;> cases eQ : j q.2 <;>
    simp [read,eP,eQ,optionRel,T.compare,A.equiv.refl,←h]

theorem readsRecordTag {Z : Type v} [MeasurableSpace Z] (n : ℕ→ℕ) :
    Reads (fun p q : Z×ℕ=>n p.2=n q.2) Cantor := by
  let F (n : ℕ) := cantorTag n Cantor.point
  exact ⟨F ∘ n ∘ Prod.snd,(measurable_of_countable F).comp
    ((measurable_of_countable n).comp measurable_snd),fun p q=>
      ((cantorTags.compare _ _ _ _).trans (and_iff_left rfl)).symm⟩

variable [Countable (Rank b)]

theorem readsBoundedRecord (L : LadderSystem.{u}) (q : Before r)
    (P : ℕ→PlacementRecord r) (hP : ∀ n,∀ p∈(P n).2,p.1≤q)
    (hRec : ∀ s : Before r,Reads (fun a z : RawPlacementPresentation b×ℕ=>
      placementLetterEq a.1 z.1 s.1 a.2 z.2) (FS L s.1.1)) :
    Reads (fun a z : (RawPlacementPresentation b×ℕ)×ℕ=>
      PlacementRecord.Match (fun p=>placementLetterEq a.1.1 z.1.1 p.1) (P a.2) (P z.2))
        (FS L q.1.1) := by
  let Z := RawPlacementPresentation b×ℕ
  let J := {s : Before r // s≤q}×ℕ
  let R (s : J) (a z : Z×ℕ) :=
    optionRel (fun i j=>placementLetterEq a.1.1 z.1.1 s.1.1.1 i j)
      (listSlot s.1.1 (P a.2).2 s.2) (listSlot s.1.1 (P z.2).2 s.2)
  have hc : Countable (Iio q.1.1) := countableOrdinalDown (inferInstanceAs (Countable (Rank b))) q.1.2.le
  have every (s : J) : Reads (R s) (FS L q.1.1) :=
    ((readsOptionalOverNat (fsTags L s.1.1.1.1) (hRec s.1.1)
      (fun n=>listSlot s.1.1 (P n).2 s.2)).comp
      (fun a : Z×ℕ=>(a.1.1,a.2)) ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).trans
      (fsMono L q.1.1 hc s.1.1.1.1 s.1.2)
  have uni : Reads (fun a z=>∀ s,R s a z) (FS L q.1.1) :=
    readsCountableSame _ (fsAbsorbs L _) R every
  have tag : Reads (fun a z : Z×ℕ=>(P a.2).1=(P z.2).1) (FS L q.1.1) :=
    (readsRecordTag (Z:=Z) (fun n=>(P n).1)).trans (by
      rw [← fs_zero L]
      exact fsMono L _ hc 0 zero_le)
  refine (readsPair _ (fsAbsorbs L _) _ _ tag uni).congr fun a z=>and_congr_right' ?_
  exact ((forall₂_slot_test (V:=fun p=>placementLetterEq a.1.1 z.1.1 p.1) q (P a.2).2 (P z.2).2 (hP _) (hP _)).trans
    ⟨fun h (s : J)=>h s.1.1 s.1.2 s.2,fun h s hs n=>h (⟨s,hs⟩,n)⟩).symm

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.readsBoundedRecord
