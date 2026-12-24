import IUPrintedTheorem458Stock
import PrintedAnchoredPlacementLiteralSource

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {b : Ordinal.{u}} {r : Rank b} {A : Type v}

structure TransferTypedWord (A : Type v) where
  type : A
  slots : ℕ→ℕ

def transferTypedTerm (schema : A→ℕ→Option (Before r)) (w : TransferTypedWord A)
    (n : ℕ) : Option (PlacementReference r) :=
  (schema w.type n).map (fun q=>(q,w.slots n))

def transferTypeCode [Countable A] : A→ℕ := (Countable.exists_injective_nat A).choose

theorem transferTypeCode_injective [Countable A] : Injective (transferTypeCode (A:=A)) :=
  (Countable.exists_injective_nat A).choose_spec

def transferEncodedSchema [Countable A] (schema : A→ℕ→Option (Before r))
    (k n : ℕ) : Option (Before r) :=
  if h : ∃ a,transferTypeCode a=k then schema h.choose n else none

theorem transferEncodedSchema_at [Countable A] (schema : A→ℕ→Option (Before r)) (a : A) (n : ℕ) :
    transferEncodedSchema schema (transferTypeCode a) n=schema a n := by
  have h : ∃ t : A,transferTypeCode t=transferTypeCode a := ⟨a,rfl⟩
  rw [transferEncodedSchema,dite_eq_left h,transferTypeCode_injective h.choose_spec]

def transferTypedPlacementWord [Countable A] (schema : A→ℕ→Option (Before r))
    (w : TransferTypedWord A) : PlacementWord r :=
  (transferTypeCode w.type,transferTypedTerm schema w)

def transferTypedRow [Countable A] (schema : A→ℕ→Option (Before r))
    (w : TransferTypedWord A) : DecorationRow r :=
  fun P=>decide ((transferTypedPlacementWord schema w).asRecords P)

theorem transferTypedRow_compare [Countable A] (schema : A→ℕ→Option (Before r))
    (w z : TransferTypedWord A) (x y : RawPlacementPresentation b) :
    PlacementRecord.Mutual (fun q=>placementLetterEq x y q.1)
      (transferTypedRow schema w) (transferTypedRow schema z) ↔
      w.type=z.type ∧ ∀ n,PlacementTermMatch x y (transferTypedTerm schema w n) (transferTypedTerm schema z n) := by
  have h := PlacementWord.mutual_iff x y (transferTypedPlacementWord schema w)
    (transferTypedPlacementWord schema z) (transferTypedRow schema w) (transferTypedRow schema z)
    (by simp [transferTypedRow]) (by simp [transferTypedRow])
  exact h.trans (and_congr transferTypeCode_injective.eq_iff Iff.rfl)

theorem transferTypedRow_measurable [Countable (Rank b)] [Countable A]
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSingletonClass A]
    (schema : A→ℕ→Option (Before r)) (w : Z→TransferTypedWord A)
    (ht : Measurable (fun z=>(w z).type)) (hs : ∀ n,Measurable (fun z=>(w z).slots n))
    (P : PlacementRecord r) : Measurable (fun z=>transferTypedRow schema (w z) P) := by
  apply measurable_decide_row
  change MeasurableSet {z | (P.1=2*(transferTypeCode (w z).type) ∧ P.2=[]) ∨
    ∃ n p,transferTypedTerm schema (w z) n=some p ∧ P.1=2*n+1 ∧ P.2=[p]}
  apply MeasurableSet.union
  · apply measurableSet_readout_and_constant
    simpa only [Set.preimage,Set.mem_singleton_iff,Function.comp_apply,eq_comm] using
      (measurableSet_singleton (x:=P.1)).preimage
        ((measurable_of_countable (fun a : A=>2*transferTypeCode a)).comp ht)
  · refine measurableSet_exists_countable_readout _ fun n=>measurableSet_exists_countable_readout _ fun p=>?_
    by_cases h : P.1=2*n+1 ∧ P.2=[p]
    · simp only [h,and_true]
      let f (a : A×ℕ) : Bool := decide ((schema a.1 n).map (fun q=>(q,a.2))=some p)
      have hF := (measurable_of_countable f).comp (ht.prodMk (hs n))
      simpa only [f,transferTypedTerm,decide_eq_true_eq,Set.preimage,Set.mem_singleton_iff,Function.comp_apply] using (measurableSet_singleton (x:=true)).preimage hF
    · simp [h]

abbrev TransferPackType (A : Type v) (r : Rank b) := List (Before r ⊕ A)

def transferPackSchema (schema : A→ℕ→Option (Before r)) (T : TransferPackType A r)
    (n : ℕ) : Option (Before r) :=
  match T[n.unpair.1]? with
  | none=>none
  | some (.inl q)=>if n.unpair.2=0 then some q else none
  | some (.inr a)=>schema a n.unpair.2

def transferPackSlots (L : List (PlacementReference r ⊕ TransferTypedWord A)) (n : ℕ) : ℕ :=
  match L[n.unpair.1]? with
  | none=>0
  | some (.inl q)=>q.2
  | some (.inr w)=>w.slots n.unpair.2

def transferPackWord (L : List (PlacementReference r ⊕ TransferTypedWord A)) :
    TransferTypedWord (TransferPackType A r) :=
  ⟨L.map (Sum.map Prod.fst TransferTypedWord.type),transferPackSlots L⟩

def transferComponentMatch (schema : A→ℕ→Option (Before r)) (x y : RawPlacementPresentation b) :
    PlacementReference r ⊕ TransferTypedWord A → PlacementReference r ⊕ TransferTypedWord A → Prop
  | .inl p,.inl q=>PlacementReference.Match (fun t=>placementLetterEq x y t.1) p q
  | .inr w,.inr z=>w.type=z.type ∧
    ∀ n,PlacementTermMatch x y (transferTypedTerm schema w n) (transferTypedTerm schema z n)
  | _,_=>False

theorem transferPackWord_compare (schema : A→ℕ→Option (Before r)) (x y : RawPlacementPresentation b)
    (L M : List (PlacementReference r ⊕ TransferTypedWord A)) :
    ((transferPackWord L).type=(transferPackWord M).type ∧ ∀ n,
      PlacementTermMatch x y (transferTypedTerm (transferPackSchema schema) (transferPackWord L) n)
        (transferTypedTerm (transferPackSchema schema) (transferPackWord M) n)) ↔
    List.Forall₂ (transferComponentMatch schema x y) L M := by
  let f : PlacementReference r ⊕ TransferTypedWord A→Before r ⊕ A := Sum.map Prod.fst TransferTypedWord.type
  let eval (p : PlacementReference r ⊕ TransferTypedWord A) (n : ℕ) : Option (PlacementReference r) :=
    match p with
    | .inl q=>if n=0 then some q else none
    | .inr w=>transferTypedTerm schema w n
  have term (N : List (PlacementReference r ⊕ TransferTypedWord A)) (j n : ℕ) :
      transferTypedTerm (transferPackSchema schema) (transferPackWord N) (Nat.pair j n) =
        (N[j]?).bind (fun p=>eval p n) := by
    simp only [transferTypedTerm,transferPackSchema,transferPackWord,transferPackSlots,Nat.unpair_pair,
      List.getElem?_map]
    cases h : N[j]? with
    | none=>rfl
    | some p=>
      cases p with
      | inl q=>by_cases hn : n=0 <;> simp [eval,hn]
      | inr w=>rfl
  have cmp (p q : PlacementReference r ⊕ TransferTypedWord A) :
      (f p=f q ∧ ∀ n,PlacementTermMatch x y (eval p n) (eval q n)) ↔
        transferComponentMatch schema x y p q := by
    rcases p with p|p <;> rcases q with q|q
    · constructor
      · exact fun h=>by simpa [eval,PlacementTermMatch,transferComponentMatch] using h.2 0
      · intro h
        exact ⟨by simp [f,h.1],fun n=>by
          by_cases hn : n=0
          · simpa [eval,hn,PlacementTermMatch,transferComponentMatch] using h
          · simp [eval,hn,PlacementTermMatch]⟩
    · simp [f,transferComponentMatch]
    · simp [f,transferComponentMatch]
    · simp [f,eval,transferComponentMatch]
  have fAll : ((L.map f)=(M.map f) ∧ ∀ (j n : ℕ),
        PlacementTermMatch x y ((L[j]?).bind (fun p=>eval p n)) ((M[j]?).bind (fun p=>eval p n))) ↔
      List.Forall₂ (transferComponentMatch schema x y) L M := by
    clear term
    induction L generalizing M with
    | nil =>
      cases M with
      | nil=>simp [PlacementTermMatch]
      | cons q M=>simp
    | cons p L ih =>
      cases M with
      | nil=>simp
      | cons q M=>
        simp only [List.map_cons,List.cons.injEq,List.forall₂_cons]
        have key :
            (∀ (j n : ℕ),PlacementTermMatch x y (((p::L)[j]?).bind (fun s=>eval s n))
              (((q::M)[j]?).bind (fun s=>eval s n))) ↔
            (∀ n,PlacementTermMatch x y (eval p n) (eval q n)) ∧ ∀ (j n : ℕ),
              PlacementTermMatch x y ((L[j]?).bind (fun s=>eval s n)) ((M[j]?).bind (fun s=>eval s n)) :=
          ⟨fun h=>⟨h 0,fun j=>h (j+1)⟩,fun h j=>by cases j with
            | zero=>exact h.1
            | succ j=>exact h.2 j⟩
        rw [key,← cmp p q,← ih M]
        tauto
  refine Iff.trans ?_ fAll
  apply and_congr Iff.rfl
  constructor
  · intro h j n
    simpa only [term] using h (Nat.pair j n)
  · intro h n
    have H := h n.unpair.1 n.unpair.2
    rw [←term,←term,Nat.pair_unpair] at H
    exact H

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.transferPackWord_compare
