import IUPrintedIntervalDegrees
import Mathlib.Logic.Equiv.List

open Set Function MeasureTheory Order
namespace InvariantsUniversality.Chapter4.Interval
noncomputable section
universe u v w
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 500000

abbrev PlacementReference {b : Ordinal.{u}} (r : Rank b) := Before r × ℕ
abbrev PlacementRecord {b : Ordinal.{u}} (r : Rank b) := ℕ × List (PlacementReference r)

/-- Every natural slot enumerates a letter; empty record sets and repeated
extensional letters are included. Ranks on finite arguments are literal. -/
abbrev RawPlacementPresentation (b : Ordinal.{u}) :=
  ∀ r : Rank b, ℕ → PlacementRecord r → Bool

def PlacementReference.Match {b : Ordinal.{u}} {r : Rank b}
    (prev : ∀ _p : Before r, ℕ → ℕ → Prop)
    (i j : PlacementReference r) : Prop :=
  i.1=j.1 ∧ prev i.1 i.2 j.2

def PlacementRecord.Match {b : Ordinal.{u}} {r : Rank b}
    (prev : ∀ _p : Before r, ℕ → ℕ → Prop) (P Q : PlacementRecord r) : Prop :=
  P.1=Q.1 ∧ List.Forall₂ (PlacementReference.Match prev) P.2 Q.2

def PlacementRecord.Mutual {b : Ordinal.{u}} {r : Rank b}
    (prev : ∀ _p : Before r, ℕ→ℕ→Prop) (P Q : PlacementRecord r→Bool) : Prop :=
  (∀ p,P p=true → ∃ q,Q q=true ∧ PlacementRecord.Match prev p q) ∧
  (∀ q,Q q=true → ∃ p,P p=true ∧ PlacementRecord.Match prev p q)

theorem placementRankWF (b : Ordinal.{u}) : WellFounded (fun p q : Rank b=>p.1<q.1) :=
  InvImage.wf Subtype.val wellFounded_lt

def placementLetterEq {b : Ordinal.{u}} (x y : RawPlacementPresentation b)
    (r : Rank b) : ℕ→ℕ→Prop :=
  (placementRankWF b).fix (fun r prev i j=>
    PlacementRecord.Mutual (fun p=>prev p.1 p.2) (x r i) (y r j)) r

theorem placementLetterEq_unfold {b : Ordinal.{u}} (x y : RawPlacementPresentation b)
    (r : Rank b) (i j : ℕ) :
    placementLetterEq x y r i j ↔
      PlacementRecord.Mutual (fun p=>placementLetterEq x y p.1) (x r i) (y r j) := by
  unfold placementLetterEq
  rw [WellFounded.fix_eq]

def PlacementRosterLe {b : Ordinal.{u}} (x y : RawPlacementPresentation b) (r : Rank b) : Prop :=
  ∀ i,∃ j,placementLetterEq x y r i j

def PlacementFirstDifference {b : Ordinal.{u}} (x y : RawPlacementPresentation b)
    (r : Rank b) : Prop :=
  (∀ s : Rank b,s.1<r.1 → PlacementRosterLe x y s ∧ PlacementRosterLe y x s) ∧
    ¬ (PlacementRosterLe x y r ∧ PlacementRosterLe y x r)

/-- Intrinsic meaning of one local path term, with its source rank
literal and with blank terms allowed. -/
def PlacementTermMatch {b : Ordinal.{u}} {r : Rank b}
    (x y : RawPlacementPresentation b) :
    Option (PlacementReference r) → Option (PlacementReference r) → Prop
  | none,none => True
  | some i,some j => PlacementReference.Match (fun p=>placementLetterEq x y p.1) i j
  | _,_ => False

abbrev PlacementWord {b : Ordinal.{u}} (r : Rank b) :=
  ℕ × (ℕ→Option (PlacementReference r))

/-- Exact header and unary records of a letter that uses a path.
The header has even tag; odd tags are reserved for positioned terms. -/
def PlacementWord.asRecords {b : Ordinal.{u}} {r : Rank b}
    (W : PlacementWord r) (P : PlacementRecord r) : Prop :=
  (P.1=2*W.1 ∧ P.2=[]) ∨
    ∃ k i,W.2 k=some i ∧ P.1=2*k+1 ∧ P.2=[i]

theorem PlacementWord.mutual_iff {b : Ordinal.{u}} {r : Rank b}
    (x y : RawPlacementPresentation b) (W V : PlacementWord r)
    (P Q : PlacementRecord r→Bool)
    (hP : ∀ a, P a=true ↔ W.asRecords a) (hQ : ∀ a,Q a=true ↔ V.asRecords a) :
    PlacementRecord.Mutual (fun p=>placementLetterEq x y p.1) P Q ↔
      W.1=V.1 ∧ ∀ n,PlacementTermMatch x y (W.2 n) (V.2 n) := by
  have head (k : ℕ) : W.asRecords (2*k,[]) ↔ k=W.1 := by
    constructor
    · intro h
      rcases h with ⟨h,_⟩ | ⟨i,a,_,h,_⟩
      · omega
      · omega
    · intro h
      exact Or.inl ⟨by omega,rfl⟩
  have sub (k : ℕ) (i : PlacementReference r)
      (U : PlacementWord r) : U.asRecords (2*k+1,[i]) ↔ U.2 k=some i := by
    constructor
    · rintro (⟨h,_⟩ | ⟨l,j,hj,h,hList⟩)
      · omega
      · have e : l=k := by omega
        have e' : i=j := List.cons.inj hList |>.1
        simpa only [e,←e'] using hj
    · exact fun h=>Or.inr ⟨k,i,h,rfl,rfl⟩
  constructor
  · rintro ⟨H,K⟩
    obtain ⟨q,hq,hq'⟩ := H (2*W.1,[]) ((hP _).2 ((head _).2 rfl))
    have hh : W.1=V.1 := by
      rcases (hQ q).1 hq with ⟨he,_⟩ | ⟨k,j,_,he,_⟩
      · have he' := hq'.1
        change 2*W.1=q.1 at he'
        omega
      · have he' := hq'.1
        change 2*W.1=q.1 at he'
        omega
    refine ⟨hh,fun n=>?_⟩
    cases eW : W.2 n with
    | none =>
      cases eV : V.2 n with
      | none => trivial
      | some j =>
        obtain ⟨p,hp,hp'⟩ := K (2*n+1,[j]) ((hQ _).2 ((sub n j V).2 eV))
        have ht := hp'.1
        change p.1=2*n+1 at ht
        rcases (hP p).1 hp with ⟨he,_⟩ | ⟨k,i,hi,he,_⟩
        · omega
        · have e : k=n := by omega
          rw [e,eW] at hi
          cases hi
    | some i =>
      obtain ⟨q,hq,hq'⟩ := H (2*n+1,[i]) ((hP _).2 ((sub n i W).2 eW))
      have ht := hq'.1
      change 2*n+1=q.1 at ht
      rcases (hQ q).1 hq with ⟨he,_⟩ | ⟨k,j,hj,he,hList⟩
      · omega
      · have e : k=n := by omega
        rw [e] at hj
        rw [hj]
        have hL := hq'.2
        change List.Forall₂ _ [i] q.2 at hL
        rw [hList] at hL
        exact (List.forall₂_cons.mp hL).1
  · rintro ⟨hTag,hTerm⟩
    constructor
    · intro p hp
      rcases (hP p).1 hp with ⟨ht,hl⟩ | ⟨n,i,hi,ht,hl⟩
      · refine ⟨(2*V.1,[]),(hQ _).2 (Or.inl ⟨rfl,rfl⟩),?_⟩
        exact ⟨ht.trans (congrArg (2*·) hTag),by rw [hl]; exact List.Forall₂.nil⟩
      · have h := hTerm n
        rw [hi] at h
        cases E : V.2 n with
        | none => rw [E] at h; exact h.elim
        | some j =>
          rw [E] at h
          refine ⟨(2*n+1,[j]),(hQ _).2 ((sub n j V).2 E),ht,?_⟩
          rw [hl]
          exact List.Forall₂.cons h List.Forall₂.nil
    · intro q hq
      rcases (hQ q).1 hq with ⟨ht,hl⟩ | ⟨n,j,hj,ht,hl⟩
      · refine ⟨(2*W.1,[]),(hP _).2 (Or.inl ⟨rfl,rfl⟩),?_⟩
        exact ⟨(congrArg (2*·) hTag).trans ht.symm,by rw [hl]; exact List.Forall₂.nil⟩
      · have h := hTerm n
        rw [hj] at h
        cases E : W.2 n with
        | none => rw [E] at h; exact h.elim
        | some i =>
          rw [E] at h
          refine ⟨(2*n+1,[i]),(hP _).2 ((sub n i W).2 E),ht.symm,?_⟩
          rw [hl]
          exact List.Forall₂.cons h List.Forall₂.nil

#print axioms placementLetterEq_unfold
#print axioms PlacementWord.mutual_iff
section ScheduledWords
variable {a b : Ordinal.{u}} (put : Rank b→Rank a)

abbrev LiveLetter (r : Rank a) := {q : Rank b // (put q).1≤r.1} × ℕ
abbrev LiveSymbol (r : Rank a) := ℕ × List (LiveLetter put r)

def liveDefault (r : Rank a) : LiveSymbol put r := (0,[])

def liveLetterMatch (x y : RawPlacementPresentation b) (r : Rank a)
    (p q : LiveLetter put r) : Prop :=
  p.1.1=q.1.1 ∧ placementLetterEq x y p.1.1 p.2 q.2

def liveSymbolMatch (x y : RawPlacementPresentation b) (r : Rank a)
    (s t : LiveSymbol put r) : Prop :=
  s.1=t.1 ∧ List.Forall₂ (liveLetterMatch put x y r) s.2 t.2

theorem liveSymbolMatch_default (x y : RawPlacementPresentation b) (r : Rank a) :
    liveSymbolMatch put x y r (liveDefault put r) (liveDefault put r) :=
  ⟨rfl,List.Forall₂.nil⟩

section Code
variable [Countable (Rank b)]

def liveEncode (r : Rank a) : LiveSymbol put r→ℕ :=
  fun s=>Nat.succ (Classical.choose (Countable.exists_injective_nat (LiveSymbol put r)) s)

theorem liveEncode_injective (r : Rank a) : Injective (liveEncode put r) :=
  Nat.succ_injective.comp (Classical.choose_spec (Countable.exists_injective_nat (LiveSymbol put r)))

def liveDecode (r : Rank a) (n : ℕ) : LiveSymbol put r := by
  classical
  exact if h : ∃ s,liveEncode put r s=n then h.choose else liveDefault put r

theorem liveDecode_encode (r : Rank a) (s : LiveSymbol put r) :
    liveDecode put r (liveEncode put r s)=s := by
  classical
  have h : ∃ t,liveEncode put r t=liveEncode put r s := ⟨s,rfl⟩
  rw [liveDecode,dite_eq_left h]
  exact liveEncode_injective put r h.choose_spec

theorem liveDecode_zero (r : Rank a) : liveDecode put r 0=liveDefault put r := by
  classical
  rw [liveDecode,dite_eq_right]
  rintro ⟨s,h⟩
  exact Nat.succ_ne_zero _ h

def scheduledAlphabetRel (x y : RawPlacementPresentation b) (r : Rank a) (i j : ℕ) : Prop :=
  liveSymbolMatch put x y r (liveDecode put r i) (liveDecode put r j)

theorem scheduledAlphabetRel_zero (x y : RawPlacementPresentation b) (r : Rank a) :
    scheduledAlphabetRel put x y r 0 0 := by
  rw [scheduledAlphabetRel,liveDecode_zero]
  exact liveSymbolMatch_default put x y r

theorem scheduledAlphabetRel_encode (x y : RawPlacementPresentation b) (r : Rank a)
    (s t : LiveSymbol put r) :
    scheduledAlphabetRel put x y r (liveEncode put r s) (liveEncode put r t) ↔
      liveSymbolMatch put x y r s t := by
  rw [scheduledAlphabetRel,liveDecode_encode,liveDecode_encode]

theorem scheduledAlphabet_oneway_iff (x y : RawPlacementPresentation b) (r : Rank a) :
    (∀ i,∃ j,scheduledAlphabetRel put x y r i j) ↔
      ∀ q : Rank b,(put q).1≤r.1 → PlacementRosterLe x y q := by
  constructor
  · intro H q hq i
    let U : LiveSymbol put r := (0,[(⟨q,hq⟩,i)])
    obtain ⟨j,hj⟩ := H (liveEncode put r U)
    unfold scheduledAlphabetRel at hj
    rw [liveDecode_encode] at hj
    have hh := hj.2
    change List.Forall₂ (liveLetterMatch put x y r) [(⟨q,hq⟩,i)]
      (liveDecode put r j).2 at hh
    obtain ⟨v,w,hv,_,_⟩ := List.forall₂_cons_left_iff.mp hh
    exact ⟨v.2,hv.2⟩
  · intro H i
    let U := liveDecode put r i
    have aux : ∀ l : List (LiveLetter put r),∃ k,List.Forall₂ (liveLetterMatch put x y r) l k := by
      intro l
      induction l with
      | nil => exact ⟨[],List.Forall₂.nil⟩
      | cons v l ih =>
        obtain ⟨j,hj⟩ := H v.1.1 v.1.2 v.2
        obtain ⟨k,hk⟩ := ih
        exact ⟨(v.1,j)::k,List.Forall₂.cons ⟨rfl,hj⟩ hk⟩
    obtain ⟨l,hl⟩ := aux U.2
    refine ⟨liveEncode put r (U.1,l),?_⟩
    unfold scheduledAlphabetRel
    rw [liveDecode_encode]
    exact ⟨rfl,hl⟩

theorem scheduledAlphabet_before_first (hi : StrictMono put) {x y : RawPlacementPresentation b}
    {q : Rank b} (H : PlacementFirstDifference x y q) (r : Rank a)
    (hr : r.1<(put q).1) :
    (∀ i,∃ j,scheduledAlphabetRel put x y r i j) ∧
      (∀ j,∃ i,scheduledAlphabetRel put y x r j i) := by
  constructor
  · apply (scheduledAlphabet_oneway_iff put _ _ _).2
    exact fun d hd=>(H.1 d (hi.lt_iff_lt.mp (hd.trans_lt hr))).1
  · apply (scheduledAlphabet_oneway_iff put _ _ _).2
    exact fun d hd=>(H.1 d (hi.lt_iff_lt.mp (hd.trans_lt hr))).2

theorem scheduledAlphabet_at_first (hi : StrictMono put) {x y : RawPlacementPresentation b}
    {q : Rank b} (H : PlacementFirstDifference x y q) :
    ((∀ i,∃ j,scheduledAlphabetRel put x y (put q) i j) ↔ PlacementRosterLe x y q) ∧
      ((∀ j,∃ i,scheduledAlphabetRel put y x (put q) j i) ↔ PlacementRosterLe y x q) := by
  constructor
  · rw [scheduledAlphabet_oneway_iff]
    refine ⟨fun h=>h q le_rfl,fun h p hp=>?_⟩
    rcases (hi.le_iff_le.mp hp).lt_or_eq with he|he
    · exact (H.1 p he).1
    · exact he.symm ▸ h
  · rw [scheduledAlphabet_oneway_iff]
    refine ⟨fun h=>h q le_rfl,fun h p hp=>?_⟩
    rcases (hi.le_iff_le.mp hp).lt_or_eq with he|he
    · exact (H.1 p he).2
    · exact he.symm ▸ h

end Code
end ScheduledWords
#print axioms scheduledAlphabet_before_first
#print axioms scheduledAlphabet_at_first

section SeedCoding
variable {a b γ : Ordinal.{u}} (put : Rank b→Rank a)

theorem placementLetter_first_iff_bits {r : Rank b} (h : IsEmpty (Before r))
    (x y : RawPlacementPresentation b) (i j : ℕ) :
    placementLetterEq x y r i j ↔
      (fun n=>x r i (n,[]))=(fun n=>y r j (n,[])) := by
  letI := h
  have H (p : PlacementRecord r) : p.2=[] := by
    cases e : p.2 with
    | nil => rfl
    | cons v t => exact isEmptyElim v.1
  rw [placementLetterEq_unfold]
  constructor
  · rintro ⟨F,R⟩
    funext n
    cases hx : x r i (n,[]) <;> cases hy : y r j (n,[])
    · rfl
    · obtain ⟨p,hp,h⟩ := R (n,[]) hy
      have he : p=(n,[]) := Prod.ext h.1 (H p)
      rw [he,hx] at hp
      cases hp
    · obtain ⟨p,hp,h⟩ := F (n,[]) hx
      have he : p=(n,[]) := Prod.ext h.1.symm (H p)
      rw [he,hy] at hp
      cases hp
    · rfl
  · intro he
    constructor
    · intro p hp
      have e : p=(p.1,[]) := Prod.ext rfl (H p)
      refine ⟨p,?_ ,rfl,?_⟩
      · rw [e] at hp ⊢
        rw [← congrFun he p.1]
        exact hp
      · rw [H p]
        exact List.Forall₂.nil
    · intro p hp
      have e : p=(p.1,[]) := Prod.ext rfl (H p)
      refine ⟨p,?_ ,rfl,?_⟩
      · rw [e] at hp ⊢
        rw [congrFun he p.1]
        exact hp
      · rw [H p]
        exact List.Forall₂.nil

theorem live_seed_no_earlier (hi : StrictMono put) (hγ : ∀ q : Rank b,γ≤(put q).1)
    (r : Rank a) (hr : r.1=γ) (v : LiveLetter put r) :
    IsEmpty (Before v.1.1) :=
  ⟨fun q=>not_lt_of_ge (hγ q.1)
    ((show (put q.1).1<(put v.1.1).1 from hi q.2).trans_le (v.1.2.trans_eq hr))⟩

theorem live_seed_same_rank (hi : StrictMono put) (hγ : ∀ q : Rank b,γ≤(put q).1)
    (r : Rank a) (hr : r.1=γ) (v w : LiveLetter put r) : v.1.1=w.1.1 := by
  apply hi.injective
  apply Subtype.ext
  exact (le_antisymm v.1.2 (hr.symm ▸ hγ v.1.1)).trans
    (le_antisymm w.1.2 (hr.symm ▸ hγ w.1.1)).symm

def placementSeedBit (r : Rank a) (x : RawPlacementPresentation b) (s : LiveSymbol put r)
    (n : ℕ) : Bool :=
  if h : n.unpair.1<s.2.length then
    let v := s.2.get ⟨n.unpair.1,h⟩
    x v.1.1 v.2 (n.unpair.2,[])
  else false

def placementSeedCode (r : Rank a) (x : RawPlacementPresentation b) (s : LiveSymbol put r) :
    ℕ→Bool :=
  cantorTag (Nat.pair s.1 s.2.length) (placementSeedBit put r x s)

theorem placementSeedCode_measurable (r : Rank a) (s : LiveSymbol put r) :
    Measurable (fun x=>placementSeedCode put r x s) := by
  apply (cantorTags.measurable _).comp
  apply measurable_pi_iff.2
  intro n
  by_cases h : n.unpair.1<s.2.length
  · simp only [placementSeedBit,dite_eq_left h]
    let v := s.2.get ⟨n.unpair.1,h⟩
    have m₁ : Measurable (fun x : RawPlacementPresentation b=>x v.1.1) := measurable_pi_apply _
    have m₂ : Measurable (fun x : ℕ→PlacementRecord v.1.1→Bool=>x v.2) := measurable_pi_apply _
    have m₃ : Measurable (fun f : PlacementRecord v.1.1→Bool=>f (n.unpair.2,[])) := measurable_pi_apply _
    exact m₃.comp (m₂.comp m₁)
  · simp [placementSeedBit,h]

theorem placementSeedBit_at (r : Rank a) (x : RawPlacementPresentation b)
    (s : LiveSymbol put r) (i n : ℕ) (h : i<s.2.length) :
    placementSeedBit put r x s (Nat.pair i n)=
      x (s.2.get ⟨i,h⟩).1.1 (s.2.get ⟨i,h⟩).2 (n,[]) := by
  unfold placementSeedBit
  generalize e : (Nat.pair i n).unpair=z
  rw [Nat.unpair_pair] at e
  subst z
  rw [dite_eq_left h]

theorem placementSeedCode_compare (hi : StrictMono put) (hγ : ∀ q : Rank b,γ≤(put q).1)
    (r : Rank a) (hr : r.1=γ) (x y : RawPlacementPresentation b) (s t : LiveSymbol put r) :
    placementSeedCode put r x s=placementSeedCode put r y t ↔ liveSymbolMatch put x y r s t := by
  have hTerm (v w : LiveLetter put r) :
      (fun n=>x v.1.1 v.2 (n,[]))=(fun n=>y w.1.1 w.2 (n,[])) ↔
        liveLetterMatch put x y r v w := by
    have he := live_seed_same_rank put hi hγ r hr v w
    unfold liveLetterMatch
    rw [show (fun n=>x v.1.1 v.2 (n,[]))=(fun n=>x w.1.1 v.2 (n,[])) from congrArg (fun q : Rank b=>fun n=>x q v.2 (n,[])) he]
    simp only [he,true_and]
    exact (placementLetter_first_iff_bits (he ▸ live_seed_no_earlier put hi hγ r hr v) x y v.2 w.2).symm
  change Cantor.rel (cantorTags.tag (Nat.pair s.1 s.2.length) (placementSeedBit put r x s))
    (cantorTags.tag (Nat.pair t.1 t.2.length) (placementSeedBit put r y t)) ↔ _
  rw [cantorTags.compare,Nat.pair_eq_pair]
  unfold liveSymbolMatch
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨⟨hTag,hLen⟩,h⟩
    refine ⟨hTag,hLen,fun i hs ht=>(hTerm _ _).1 ?_⟩
    funext n
    have hh := congrFun h (Nat.pair i n)
    simpa only [placementSeedBit_at put r x s i n hs,placementSeedBit_at put r y t i n ht] using hh
  · rintro ⟨hTag,hLen,h⟩
    refine ⟨⟨hTag,hLen⟩,?_⟩
    funext n
    by_cases hs : n.unpair.1<s.2.length
    · have ht : n.unpair.1<t.2.length := hLen ▸ hs
      simpa only [placementSeedBit,dite_eq_left hs,dite_eq_left ht] using
        congrFun ((hTerm _ _).2 (h _ hs ht)) n.unpair.2
    · have ht : ¬ n.unpair.1<t.2.length := hLen ▸ hs
      simp only [placementSeedBit,dite_eq_right hs,dite_eq_right ht]

end SeedCoding
#print axioms placementSeedCode_compare

section ExplicitRows
variable {A : Type*} [Countable A] {X : Type*} [MeasurableSpace X]

/-- A row references only actual canonical slots. The representing list
is countable without requiring a canonical enumeration of its values. -/
def rowOnCanonicalSlots (port : A→ℕ) (P : A→Prop) (n : ℕ) : Bool := by
  classical
  exact decide (∃ s, P s ∧ port s=n)

theorem rowOnCanonicalSlots_test (port : A→ℕ) (P : A→Prop) (n : ℕ) :
    rowOnCanonicalSlots port P n=true ↔ ∃ s,P s ∧ port s=n := by
  simp [rowOnCanonicalSlots]

theorem rowOnCanonicalSlots_measurable (port : A→ℕ) (P : X→A→Prop)
    (H : ∀ s : A, MeasurableSet {x | P x s}) :
    Measurable (fun x=>rowOnCanonicalSlots port (P x)) := by
  classical
  apply measurable_pi_iff.2
  intro n
  have h : MeasurableSet {x | ∃ s,P x s ∧ port s=n} := by
    have hm (s : A) : MeasurableSet {x | P x s ∧ port s=n} := by
      by_cases hEq : port s=n
      · simpa only [hEq,and_true] using H s
      · simp [hEq]
    convert MeasurableSet.iUnion hm using 1
    ext x
    simp only [mem_ofPred_eq,mem_iUnion]
  have e : (fun x=>rowOnCanonicalSlots port (P x) n) =
      Set.piecewise {x | ∃ s,P x s ∧ port s=n} (fun _=>true) (fun _=>false) := by
    funext x
    by_cases Hx : ∃ s,P x s ∧ port s=n <;> simp [rowOnCanonicalSlots,Set.piecewise,Hx]
  rw [e]
  exact Measurable.piecewise h measurable_const measurable_const

theorem rowOnCanonicalSlots_compare (port : A→ℕ) (P Q : A→Prop) (V : ℕ→ℕ→Prop)
    (R : A→A→Prop) (H : ∀ s t,V (port s) (port t) ↔ R s t) :
    neighborEq V (rowOnCanonicalSlots port P) (rowOnCanonicalSlots port Q) ↔
      (∀ s,P s→∃ t,Q t ∧ R s t) ∧ (∀ t,Q t→∃ s,P s ∧ R s t) := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro s hs
      obtain ⟨j,hj,hv⟩ := h (port s) ((rowOnCanonicalSlots_test port P _).2 ⟨s,hs,rfl⟩)
      obtain ⟨t,ht,rfl⟩ := (rowOnCanonicalSlots_test port Q j).1 hj
      exact ⟨t,ht,(H _ _).1 hv⟩
    · intro t ht
      obtain ⟨i,hi,hv⟩ := k (port t) ((rowOnCanonicalSlots_test port Q _).2 ⟨t,ht,rfl⟩)
      obtain ⟨s,hs,rfl⟩ := (rowOnCanonicalSlots_test port P i).1 hi
      exact ⟨s,hs,(H _ _).1 hv⟩
  · rintro ⟨h,k⟩
    constructor
    · intro i hi
      obtain ⟨s,hs,rfl⟩ := (rowOnCanonicalSlots_test port P i).1 hi
      obtain ⟨t,ht,hr⟩ := h s hs
      exact ⟨port t,(rowOnCanonicalSlots_test port Q _).2 ⟨t,ht,rfl⟩,(H _ _).2 hr⟩
    · intro j hj
      obtain ⟨t,ht,rfl⟩ := (rowOnCanonicalSlots_test port Q j).1 hj
      obtain ⟨s,hs,hr⟩ := k t ht
      exact ⟨port s,(rowOnCanonicalSlots_test port P _).2 ⟨s,hs,rfl⟩,(H _ _).2 hr⟩
end ExplicitRows
#print axioms rowOnCanonicalSlots_compare

section SuccessorComponentBanks
variable {a b : Ordinal.{u}} (put : Rank b→Rank a)
  {r : Rank a} (p : Before r) (hp : p.1.1+1=r.1)

def BankComparison {A : Type*} (R : A→A→Prop) (P Q : Set A) : Prop :=
  (∀ i∈P,∃ j∈Q,R i j) ∧ (∀ j∈Q,∃ i∈P,R i j)

include hp in
theorem new_placed_iff_rank (v : LiveLetter put r) :
    ¬ (put v.1.1).1≤p.1.1 ↔ put v.1.1=r := by
  constructor
  · intro h
    apply Subtype.ext
    refine le_antisymm v.1.2 ?_
    by_contra! H
    exact h (Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one,hp]))
  · intro h ha
    rw [h] at ha
    exact (not_le_of_gt p.2) ha

def oldPlacedLetter (v : LiveLetter put r) (h : (put v.1.1).1≤p.1.1) :
    LiveLetter put p.1 :=
  (⟨v.1.1,h⟩,v.2)

def newRecordRef (hi : StrictMono put) {q : Rank b} (hq : put q=r)
    (v : PlacementReference q) : LiveLetter put p.1 := by
  refine ⟨⟨v.1.1,?_⟩,v.2⟩
  have h : (put v.1.1).1<(put q).1 := hi v.1.2
  apply Order.lt_succ_iff.1
  rwa [Order.succ_eq_add_one,hp,←hq]

def recordLiveToken (hi : StrictMono put) {q : Rank b} (hq : put q=r)
    (v : PlacementRecord q) : LiveSymbol put p.1 :=
  (v.1+2,v.2.map (newRecordRef put p hp hi hq))

theorem recordLiveToken_match (hi : StrictMono put) {q : Rank b} (hq : put q=r)
    (x y : RawPlacementPresentation b) (U V : PlacementRecord q) :
    liveSymbolMatch put x y p.1 (recordLiveToken put p hp hi hq U)
      (recordLiveToken put p hp hi hq V) ↔
        PlacementRecord.Match (fun w=>placementLetterEq x y w.1) U V := by
  unfold liveSymbolMatch recordLiveToken PlacementRecord.Match
  simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff,Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    apply List.Forall₂.imp _ k
    intro v w h
    exact ⟨Subtype.ext h.1,h.2⟩
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    apply List.Forall₂.imp _ k
    intro v w h
    exact ⟨congrArg (fun q : Before _=>q.1) h.1,h.2⟩

def successorLetterBank (hi : StrictMono put) (x : RawPlacementPresentation b)
    (v : LiveLetter put r) : Set (LiveSymbol put p.1) := by
  classical
  exact if h : (put v.1.1).1≤p.1.1 then {(0,[oldPlacedLetter put p v h])}
    else insert (1,[]) (recordLiveToken put p hp hi ((new_placed_iff_rank put p hp v).1 h) ''
      {z | x v.1.1 v.2 z=true})

theorem successorLetterBank_compare (hi : StrictMono put) (x y : RawPlacementPresentation b)
    (v w : LiveLetter put r) :
    BankComparison (liveSymbolMatch put x y p.1)
      (successorLetterBank put p hp hi x v) (successorLetterBank put p hp hi y w) ↔
      liveLetterMatch put x y r v w := by
  classical
  by_cases hv : (put v.1.1).1≤p.1.1
  · by_cases hw : (put w.1.1).1≤p.1.1
    · rw [successorLetterBank,dite_eq_left hv,successorLetterBank,dite_eq_left hw]
      constructor
      · intro H
        obtain ⟨j,hj,h⟩ := H.1 _ (mem_singleton _)
        rw [mem_singleton_iff.mp hj] at h
        exact (List.forall₂_cons.mp h.2).1
      · intro H
        have h : liveSymbolMatch put x y p.1 (0,[oldPlacedLetter put p v hv])
            (0,[oldPlacedLetter put p w hw]) := ⟨rfl,List.Forall₂.cons H List.Forall₂.nil⟩
        exact ⟨fun _ hI=>⟨_,mem_singleton _,(mem_singleton_iff.mp hI).symm ▸ h⟩,
          fun _ hJ=>⟨_,mem_singleton _,(mem_singleton_iff.mp hJ).symm ▸ h⟩⟩
    · rw [successorLetterBank,dite_eq_left hv,successorLetterBank,dite_eq_right hw]
      constructor
      · intro H
        obtain ⟨j,hj,h⟩ := H.1 _ (mem_singleton _)
        rcases mem_insert_iff.mp hj with e | ⟨z,hz,e⟩
        · have ht := h.1
          rw [e] at ht
          cases ht
        · have ht := h.1
          rw [←e] at ht
          change 0=z.1+2 at ht
          omega
      · intro H
        apply False.elim (hw ?_)
        rw [← H.1]
        exact hv
  · by_cases hw : (put w.1.1).1≤p.1.1
    · rw [successorLetterBank,dite_eq_right hv,successorLetterBank,dite_eq_left hw]
      constructor
      · intro H
        obtain ⟨i,hi',h⟩ := H.2 _ (mem_singleton _)
        rcases mem_insert_iff.mp hi' with e | ⟨z,hz,e⟩
        · have ht := h.1
          rw [e] at ht
          cases ht
        · have ht := h.1
          rw [←e] at ht
          change z.1+2=0 at ht
          omega
      · intro H
        apply False.elim (hv ?_)
        rw [H.1]
        exact hw
    · have hv' := (new_placed_iff_rank put p hp v).1 hv
      have hw' := (new_placed_iff_rank put p hp w).1 hw
      have H : v.1.1=w.1.1 := hi.injective (hv'.trans hw'.symm)
      rcases v with ⟨⟨q,hq⟩,i⟩
      rcases w with ⟨⟨d,hd⟩,j⟩
      change q=d at H
      subst d
      have both :
          BankComparison (liveSymbolMatch put x y p.1)
            (insert (1,[]) (recordLiveToken put p hp hi hv' '' {z | x q i z=true}))
            (insert (1,[]) (recordLiveToken put p hp hi hv' '' {z | y q j z=true})) ↔
          PlacementRecord.Mutual (fun t=>placementLetterEq x y t.1) (x q i) (y q j) := by
        constructor
        · rintro ⟨F,G⟩
          constructor
          · intro P hP
            obtain ⟨T,hT,h⟩ := F _ (mem_insert_of_mem _ (mem_image_of_mem _ hP))
            rcases mem_insert_iff.mp hT with e | ⟨Q,hQ,rfl⟩
            · have h' := h.1
              rw [e] at h'
              change P.1+2=1 at h'
              omega
            · exact ⟨Q,hQ,(recordLiveToken_match put p hp hi hv' x y P Q).1 h⟩
          · intro Q hQ
            obtain ⟨T,hT,h⟩ := G _ (mem_insert_of_mem _ (mem_image_of_mem _ hQ))
            rcases mem_insert_iff.mp hT with e | ⟨P,hP,rfl⟩
            · have h' := h.1
              rw [e] at h'
              change 1=Q.1+2 at h'
              omega
            · exact ⟨P,hP,(recordLiveToken_match put p hp hi hv' x y P Q).1 h⟩
        · rintro ⟨F,G⟩
          constructor
          · intro P hP
            rcases mem_insert_iff.mp hP with e | hin
            · subst P
              exact ⟨_,mem_insert _ _,rfl,List.Forall₂.nil⟩
            · obtain ⟨P',hP',e⟩ := hin
              obtain ⟨Q,hQ,h⟩ := F P' hP'
              exact ⟨_,mem_insert_of_mem _ (mem_image_of_mem _ hQ),
                e ▸ (recordLiveToken_match put p hp hi hv' x y P' Q).2 h⟩
          · intro Q hQ
            rcases mem_insert_iff.mp hQ with e | hin
            · subst Q
              exact ⟨_,mem_insert _ _,rfl,List.Forall₂.nil⟩
            · obtain ⟨Q',hQ',e⟩ := hin
              obtain ⟨P,hP,h⟩ := G Q' hQ'
              exact ⟨_,mem_insert_of_mem _ (mem_image_of_mem _ hP),
                e ▸ (recordLiveToken_match put p hp hi hv' x y P Q').2 h⟩
      rw [successorLetterBank,dite_eq_right hv,successorLetterBank,dite_eq_right hw]
      change _ ↔ q=q ∧ placementLetterEq x y q i j
      simpa only [true_and,placementLetterEq_unfold,eq_self] using both
end SuccessorComponentBanks
#print axioms successorLetterBank_compare

section SuccessorRowPacking
variable {a b : Ordinal.{u}} (put : Rank b→Rank a) (r : Rank a) (p : Before r)
    (hp : p.1.1+1=r.1) (hi : StrictMono put)

def successorRowHeader (s : LiveSymbol put r) : LiveSymbol put p.1 :=
  (Nat.pair 0 (Nat.pair s.1 s.2.length),[])

def successorRowTag (k : ℕ) (v : LiveSymbol put p.1) : LiveSymbol put p.1 :=
  (Nat.pair (k+1) v.1,v.2)

theorem successorRowHeader_match (x y : RawPlacementPresentation b) (s t : LiveSymbol put r) :
    liveSymbolMatch put x y p.1 (successorRowHeader put r p s) (successorRowHeader put r p t) ↔
      s.1=t.1 ∧ s.2.length=t.2.length := by
  simp [liveSymbolMatch,successorRowHeader,Nat.pair_eq_pair]

theorem successorRowTag_match (x y : RawPlacementPresentation b) (i j : ℕ) (v w : LiveSymbol put p.1) :
    liveSymbolMatch put x y p.1 (successorRowTag put r p i v) (successorRowTag put r p j w) ↔
      i=j ∧ liveSymbolMatch put x y p.1 v w := by
  simp only [liveSymbolMatch,successorRowTag,Nat.pair_eq_pair,Nat.succ.injEq]
  exact and_assoc

theorem successorRowHeader_notTag (x y : RawPlacementPresentation b) (s : LiveSymbol put r)
    (i : ℕ) (v : LiveSymbol put p.1) :
    ¬ liveSymbolMatch put x y p.1 (successorRowHeader put r p s) (successorRowTag put r p i v) := by
  intro H
  have he := (Nat.pair_eq_pair.mp H.1).1
  omega

theorem successorRowTag_notHeader (x y : RawPlacementPresentation b) (s : LiveSymbol put r)
    (i : ℕ) (v : LiveSymbol put p.1) :
    ¬ liveSymbolMatch put x y p.1 (successorRowTag put r p i v) (successorRowHeader put r p s) := by
  intro H
  have he := (Nat.pair_eq_pair.mp H.1).1
  omega

def successorWordBank (x : RawPlacementPresentation b) (s : LiveSymbol put r) :
    Set (LiveSymbol put p.1) :=
  {z | z=successorRowHeader put r p s ∨
    ∃ (k : ℕ) (hk : k<s.2.length) (u : LiveSymbol put p.1),
      u ∈ successorLetterBank put p hp hi x (s.2.get ⟨k,hk⟩) ∧
        z=successorRowTag put r p k u}

theorem successorWordBank_compare (x y : RawPlacementPresentation b) (s t : LiveSymbol put r) :
    BankComparison (liveSymbolMatch put x y p.1)
      (successorWordBank put r p hp hi x s) (successorWordBank put r p hp hi y t) ↔
      liveSymbolMatch put x y r s t := by
  constructor
  · rintro ⟨H,K⟩
    obtain ⟨j,hj,hj'⟩ := H (successorRowHeader put r p s) (Or.inl rfl)
    have headEq := (successorRowHeader_match put r p x y s t).1 (by
      rcases hj with rfl | ⟨k,hk,u,hu,rfl⟩
      · exact hj'
      · exact (successorRowHeader_notTag put r p x y s k u hj').elim)
    refine ⟨headEq.1,List.forall₂_of_length_eq_of_get headEq.2 (fun i hs ht=>?_ )⟩
    apply (successorLetterBank_compare put p hp hi x y _ _).1
    constructor
    · intro v hv
      obtain ⟨w,hw,hw'⟩ := H (successorRowTag put r p i v) (Or.inr ⟨i,hs,v,hv,rfl⟩)
      rcases hw with rfl | ⟨k,hk,u,hu,rfl⟩
      · exact (successorRowTag_notHeader put r p x y t i v hw').elim
      · obtain ⟨rfl,h⟩ := (successorRowTag_match put r p x y i k v u).1 hw'
        exact ⟨u,hu,h⟩
    · intro w hw
      obtain ⟨v,hv,hv'⟩ := K (successorRowTag put r p i w) (Or.inr ⟨i,ht,w,hw,rfl⟩)
      rcases hv with rfl | ⟨k,hk,u,hu,rfl⟩
      · exact (successorRowHeader_notTag put r p x y s i w hv').elim
      · obtain ⟨rfl,h⟩ := (successorRowTag_match put r p x y k i u w).1 hv'
        exact ⟨u,hu,h⟩
  · rintro ⟨hTag,hWord⟩
    have hl := hWord.length_eq
    have HH := (successorRowHeader_match put r p x y s t).2 ⟨hTag,hl⟩
    constructor
    · intro v hv
      rcases hv with rfl | ⟨i,hs,u,hu,rfl⟩
      · exact ⟨_,Or.inl rfl,HH⟩
      · have ht : i<t.2.length := hl ▸ hs
        obtain ⟨w,hw,h⟩ := ((successorLetterBank_compare put p hp hi x y _ _).2
          (hWord.get hs ht)).1 u hu
        exact ⟨_,Or.inr ⟨i,ht,w,hw,rfl⟩,
          (successorRowTag_match put r p x y i i u w).2 ⟨rfl,h⟩⟩
    · intro w hw
      rcases hw with rfl | ⟨i,ht,u,hu,rfl⟩
      · exact ⟨_,Or.inl rfl,HH⟩
      · have hs : i<s.2.length := hl.symm ▸ ht
        obtain ⟨v,hv,h⟩ := ((successorLetterBank_compare put p hp hi x y _ _).2
          (hWord.get hs ht)).2 u hu
        exact ⟨_,Or.inr ⟨i,hs,v,hv,rfl⟩,
          (successorRowTag_match put r p x y i i v u).2 ⟨rfl,h⟩⟩
end SuccessorRowPacking
#print axioms successorWordBank_compare

section SuccessorPhysicalRow
variable {a b : Ordinal.{u}} (put : Rank b→Rank a) [Countable (Rank b)]
   {D : DiagramSpec a} (At : AddressAtlas D) (r : Rank a) (p : Before r)
   (hp : p.1.1+1=r.1) (hi : StrictMono put)

theorem measurableSet_exists_countable_readout {X A : Type*} [MeasurableSpace X] [Countable A]
    (P : X→A→Prop) (h : ∀ a,MeasurableSet {x | P x a}) :
    MeasurableSet {x | ∃ a,P x a} := by
  convert MeasurableSet.iUnion h using 1
  ext x
  simp only [mem_ofPred_eq,mem_iUnion]

theorem measurableSet_readout_and_constant {X : Type*} [MeasurableSpace X]
    (P : X→Prop) (q : Prop) (hP : MeasurableSet {x | P x}) :
    MeasurableSet {x | P x ∧ q} := by
  by_cases hq : q
  · simpa only [hq,and_true] using hP
  · simp [hq]

theorem successorLetterBank_measurable (v : LiveLetter put r) (z : LiveSymbol put p.1) :
    MeasurableSet {x : RawPlacementPresentation b | z∈successorLetterBank put p hp hi x v} := by
  classical
  by_cases hv : (put v.1.1).1≤p.1.1
  · simp only [successorLetterBank,dite_eq_left hv]
    by_cases h : z∈({(0,[oldPlacedLetter put p v hv])} : Set (LiveSymbol put p.1)) <;> simp [h]
  · simp only [successorLetterBank,dite_eq_right hv,mem_insert_iff,mem_image]
    by_cases hz : z=(1,[])
    · simp [hz]
    · simp only [hz,false_or]
      apply measurableSet_exists_countable_readout
      intro q
      apply measurableSet_readout_and_constant
      have m₁ : Measurable (fun x : RawPlacementPresentation b=>x v.1.1) := measurable_pi_apply _
      have m₂ : Measurable (fun x : ℕ→PlacementRecord v.1.1→Bool=>x v.2) := measurable_pi_apply _
      have m₃ : Measurable (fun f : PlacementRecord v.1.1→Bool=>f q) := measurable_pi_apply _
      exact (m₃.comp (m₂.comp m₁)) (MeasurableSet.singleton true)

theorem successorWordBank_measurable (s : LiveSymbol put r) (z : LiveSymbol put p.1) :
    MeasurableSet {x : RawPlacementPresentation b | z∈successorWordBank put r p hp hi x s} := by
  classical
  by_cases hz : z=successorRowHeader put r p s
  · simp [successorWordBank,hz]
  · have HH (k : Fin s.2.length) :
        MeasurableSet {x : RawPlacementPresentation b |
          ∃ u : LiveSymbol put p.1,
            u∈successorLetterBank put p hp hi x (s.2.get k) ∧
              z=successorRowTag put r p k u} := by
      apply measurableSet_exists_countable_readout
      intro u
      exact measurableSet_readout_and_constant _ _ (successorLetterBank_measurable put r p hp hi _ _)
    have H := measurableSet_exists_countable_readout _ HH
    convert H using 1
    ext x
    simp only [successorWordBank,mem_ofPred_eq,hz,false_or]
    exact ⟨fun ⟨k,hk,u,h₁,h₂⟩=>⟨⟨k,hk⟩,u,h₁,h₂⟩,
      fun ⟨k,u,h₁,h₂⟩=>⟨k,k.prop,u,h₁,h₂⟩⟩

def successorPlacementRow (x : RawPlacementPresentation b) (s : ℕ) : ℕ→Bool :=
  rowOnCanonicalSlots (fun z=>At.canon p.1 (liveEncode put p.1 z))
    (fun z=>z∈successorWordBank put r p hp hi x (liveDecode put r s))

theorem successorPlacementRow_measurable (s : ℕ) :
    Measurable (fun x=>successorPlacementRow put At r p hp hi x s) :=
  rowOnCanonicalSlots_measurable _ _ fun z=>successorWordBank_measurable put r p hp hi _ z

theorem successorPlacementRow_compare (x y : RawPlacementPresentation b) (s t : ℕ)
    (V : ℕ→ℕ→Prop)
    (hv : ∀ i j,V (At.canon p.1 i) (At.canon p.1 j) ↔ scheduledAlphabetRel put x y p.1 i j) :
    neighborEq V (successorPlacementRow put At r p hp hi x s) (successorPlacementRow put At r p hp hi y t) ↔
      scheduledAlphabetRel put x y r s t := by
  unfold successorPlacementRow scheduledAlphabetRel
  refine (rowOnCanonicalSlots_compare _ _ _ _ (liveSymbolMatch put x y p.1) (fun i j=>
    (hv _ _).trans (scheduledAlphabetRel_encode put x y p.1 i j))).trans ?_
  exact successorWordBank_compare put r p hp hi x y _ _
end SuccessorPhysicalRow
#print axioms successorPlacementRow_measurable
#print axioms successorPlacementRow_compare

section ActualPathCode
variable {b : Ordinal.{u}} [Countable (Rank b)]

abbrev RawAugmentedPlacement (b : Ordinal.{u}) :=
  RawPlacementPresentation b × (∀ _q : Rank b, ℕ→ℕ × (ℕ→ℕ))

def pathRefEncode (q : Rank b) (v : PlacementReference q) : ℕ :=
  Nat.succ (Classical.choose (Countable.exists_injective_nat (PlacementReference q)) v)

theorem pathRefEncode_injective (q : Rank b) : Injective (pathRefEncode q) :=
  Nat.succ_injective.comp (Classical.choose_spec (Countable.exists_injective_nat (PlacementReference q)))

def pathRefDecode (q : Rank b) (n : ℕ) : Option (PlacementReference q) := by
  classical
  exact if t : ∃ v,pathRefEncode q v=n then some t.choose else none

theorem pathRefDecode_encode (q : Rank b) (v : PlacementReference q) :
    pathRefDecode q (pathRefEncode q v)=some v := by
  classical
  let h : ∃ w,pathRefEncode q w=pathRefEncode q v := ⟨v,rfl⟩
  rw [pathRefDecode,dite_eq_left h,pathRefEncode_injective q h.choose_spec]

theorem pathRefDecode_zero (q : Rank b) :
    pathRefDecode q 0=none := by
  classical
  rw [pathRefDecode,dite_eq_right]
  exact fun ⟨_,hv⟩=>Nat.succ_ne_zero _ hv

def actualPlacementWord (z : RawAugmentedPlacement b) (q : Rank b) (i : ℕ) :
    PlacementWord q :=
  ((z.2 q i).1,fun n=>pathRefDecode q ((z.2 q i).2 n))

def interpretedPlacement (pathRanks : Set (Rank b)) (z : RawAugmentedPlacement b) :
    RawPlacementPresentation b := fun q i P=>by
  classical
  exact if q∈pathRanks then decide ((actualPlacementWord z q i).asRecords P) else z.1 q i P

theorem interpretedPlacement_path (pathRanks : Set (Rank b)) (z : RawAugmentedPlacement b)
    {q : Rank b} (hq : q∈pathRanks) (i : ℕ) (P : PlacementRecord q) :
    interpretedPlacement pathRanks z q i P=true ↔ (actualPlacementWord z q i).asRecords P := by
  simp [interpretedPlacement,hq]

theorem actualPlacementWord_header_measurable (q : Rank b) (i : ℕ) :
    Measurable (fun z : RawAugmentedPlacement b=>(actualPlacementWord z q i).1) := by
  have m₁ : Measurable (fun z : RawAugmentedPlacement b=>z.2 q) :=
    (measurable_pi_apply q).comp measurable_snd
  have m₂ : Measurable (fun z : RawAugmentedPlacement b=>z.2 q i) := (measurable_pi_apply i).comp m₁
  change Measurable (fun z : RawAugmentedPlacement b=>(z.2 q i).1)
  exact measurable_fst.comp m₂

theorem actualPlacementWord_rawTerm_measurable (q : Rank b) (i n : ℕ) :
    Measurable (fun z : RawAugmentedPlacement b=>(z.2 q i).2 n) := by
  have m₁ : Measurable (fun z : RawAugmentedPlacement b=>z.2 q) :=
    (measurable_pi_apply q).comp measurable_snd
  have m₂ : Measurable (fun z : RawAugmentedPlacement b=>z.2 q i) := (measurable_pi_apply i).comp m₁
  exact (measurable_pi_apply n).comp (measurable_snd.comp m₂)

theorem actualPlacementWord_accept_measurable (q : Rank b) (i : ℕ) (P : PlacementRecord q) :
    MeasurableSet {z : RawAugmentedPlacement b | (actualPlacementWord z q i).asRecords P} := by
  have h₁ : MeasurableSet {z : RawAugmentedPlacement b | P.1=2*(actualPlacementWord z q i).1} :=
    actualPlacementWord_header_measurable q i
      ((Set.to_countable {k : ℕ | P.1=2*k}).measurableSet)
  have h₂ : MeasurableSet {z : RawAugmentedPlacement b | P.1=2*(actualPlacementWord z q i).1 ∧ P.2=[]} :=
    measurableSet_readout_and_constant _ _ h₁
  have h₃ : MeasurableSet {z : RawAugmentedPlacement b | ∃ (n : ℕ) (e : PlacementReference q),
      (actualPlacementWord z q i).2 n=some e ∧ P.1=2*n+1 ∧ P.2=[e]} := by
    apply measurableSet_exists_countable_readout
    intro n
    apply measurableSet_exists_countable_readout
    intro e
    apply measurableSet_readout_and_constant
    exact actualPlacementWord_rawTerm_measurable q i n
      ((Set.to_countable {k : ℕ | pathRefDecode q k=some e}).measurableSet)
  exact h₂.union h₃

theorem interpretedPlacement_measurable (pathRanks : Set (Rank b)) :
    Measurable (interpretedPlacement pathRanks) := by
  classical
  apply measurable_pi_iff.2
  intro q
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro P
  by_cases hq : q∈pathRanks
  · simp only [interpretedPlacement,hq,ite_true]
    let E := {z : RawAugmentedPlacement b | (actualPlacementWord z q i).asRecords P}
    have he : (fun z=>decide ((actualPlacementWord z q i).asRecords P)) =
        Set.piecewise E (fun _=>true) (fun _=>false) := by
      funext z
      by_cases h : (actualPlacementWord z q i).asRecords P <;> simp [E,Set.piecewise,h]
    rw [he]
    exact Measurable.piecewise (actualPlacementWord_accept_measurable q i P)
      measurable_const measurable_const
  · simp only [interpretedPlacement,hq,ite_false]
    have h₁ : Measurable (fun z : RawAugmentedPlacement b=>z.1 q) :=
      (measurable_pi_apply q).comp measurable_fst
    have h₂ : Measurable (fun z : RawAugmentedPlacement b=>z.1 q i) := (measurable_pi_apply i).comp h₁
    exact (measurable_pi_apply P).comp h₂

theorem interpretedPlacement_word_compare (pathRanks : Set (Rank b)) (x y : RawAugmentedPlacement b)
    {q : Rank b} (hq : q∈pathRanks) (i j : ℕ) :
    placementLetterEq (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) q i j ↔
      (actualPlacementWord x q i).1=(actualPlacementWord y q j).1 ∧
        ∀ n,PlacementTermMatch (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y)
          ((actualPlacementWord x q i).2 n) ((actualPlacementWord y q j).2 n) :=
  (placementLetterEq_unfold _ _ _ _ _).trans
    (PlacementWord.mutual_iff _ _ _ _ _ _
      (interpretedPlacement_path pathRanks x hq i) (interpretedPlacement_path pathRanks y hq j))
end ActualPathCode
#print axioms interpretedPlacement_measurable
#print axioms interpretedPlacement_word_compare

section LimitReadout
variable {a b : Ordinal.{u}} (put : Rank b→Rank a) [Countable (Rank b)]
  (pathRanks : Set (Rank b)) (r : Rank a)

abbrev StrictlyLiveRank := {q : Rank b // (put q).1<r.1}

/-- A term's absence is not a zero-valued letter. For a present term
the actual source rank is retained by its own task. -/
def optionalEarlierCode {q : Rank b} (T : Option (PlacementReference q))
    (v : StrictlyLiveRank put r) : Option ℕ := by
  classical
  exact T.bind fun e=>if e.1.1=v.1 then some e.2 else none

def OptionalLetterMatch (x y : RawPlacementPresentation b) (q : Rank b) :
    Option ℕ→Option ℕ→Prop
  | none,none => True
  | some i,some j => placementLetterEq x y q i j
  | _,_ => False

theorem optionalEarlierCode_compare (hi : StrictMono put) {q : Rank b} (hq : put q=r)
    (x y : RawPlacementPresentation b) (P Q : Option (PlacementReference q)) :
    (∀ v : StrictlyLiveRank put r, OptionalLetterMatch x y v.1
      (optionalEarlierCode put r P v) (optionalEarlierCode put r Q v)) ↔ PlacementTermMatch x y P Q := by
  classical
  have hAt (u : PlacementReference q) : (put u.1.1).1<r.1 := by
    have h : (put u.1.1).1<(put q).1 := hi u.1.2
    simpa only [hq] using h
  cases P with
  | none =>
    cases Q with
    | none => simp [optionalEarlierCode,OptionalLetterMatch,PlacementTermMatch]
    | some v =>
      constructor
      · intro H
        have h := H ⟨v.1.1,hAt v⟩
        simpa [optionalEarlierCode,OptionalLetterMatch,PlacementTermMatch] using h
      · exact False.elim
  | some u =>
    cases Q with
    | none =>
      constructor
      · intro H
        have h := H ⟨u.1.1,hAt u⟩
        simpa [optionalEarlierCode,OptionalLetterMatch,PlacementTermMatch] using h
      · exact False.elim
    | some v =>
      constructor
      · intro H
        have h := H ⟨u.1.1,hAt u⟩
        by_cases he : v.1.1=u.1.1
        · refine ⟨Subtype.ext he.symm,?_⟩
          simpa [optionalEarlierCode,OptionalLetterMatch,he] using h
        · have hf : False := by simpa [optionalEarlierCode,OptionalLetterMatch,he] using h
          exact hf.elim
      · rintro ⟨he,h⟩ v'
        have e : u.1.1=v.1.1 := congrArg Subtype.val he
        by_cases ht : v.1.1=v'.1
        · have hu : u.1.1=v'.1 := e.trans ht
          have h' : placementLetterEq x y v'.1 u.2 v.2 := hu ▸ h
          simpa [optionalEarlierCode,OptionalLetterMatch,ht,hu] using h'
        · have hu : ¬ u.1.1=v'.1 := fun h'=>ht (e.symm.trans h')
          simp [optionalEarlierCode,OptionalLetterMatch,ht,hu]

def lateLetterNumber (z : RawAugmentedPlacement b) (v : LiveLetter put r) (n : ℕ) : ℕ := by
  classical
  exact if (put v.1.1).1<r.1 then 0 else
    if v.1.1.1=0 then (if interpretedPlacement pathRanks z v.1.1 v.2 (n,[]) then 1 else 0)
    else if n=0 then (actualPlacementWord z v.1.1 v.2).1 else 0

def lateLetterReference (z : RawAugmentedPlacement b) (v : LiveLetter put r) (n : ℕ)
    (q : StrictlyLiveRank put r) : Option ℕ := by
  classical
  exact if (put v.1.1).1<r.1 then
    if n=0 ∧ v.1.1=q.1 then some v.2 else none
  else if v.1.1.1=0 ∨ n=0 then none else
    optionalEarlierCode put r ((actualPlacementWord z v.1.1 v.2).2 (n-1)) q

theorem lateLetterNumber_measurable (v : LiveLetter put r) (n : ℕ) :
    Measurable (fun z=>lateLetterNumber put pathRanks r z v n) := by
  classical
  by_cases hv : (put v.1.1).1<r.1
  · simpa [lateLetterNumber,hv] using (measurable_const : Measurable fun _ : RawAugmentedPlacement b=>0)
  · by_cases h0 : v.1.1.1=0
    · simp only [lateLetterNumber,hv,ite_false,h0,ite_true]
      have m₁ := (measurable_pi_apply v.1.1).comp (interpretedPlacement_measurable pathRanks)
      have m₂ : Measurable (fun z : RawAugmentedPlacement b=>interpretedPlacement pathRanks z v.1.1 v.2) :=
        (measurable_pi_apply v.2).comp m₁
      have m₃ : Measurable (fun z : RawAugmentedPlacement b=>interpretedPlacement pathRanks z v.1.1 v.2 (n,[])) :=
        (measurable_pi_apply (n,[])).comp m₂
      exact (measurable_of_countable (fun v : Bool=>if v then (1:ℕ) else 0)).comp m₃
    · by_cases hn : n=0
      · simpa [lateLetterNumber,hv,h0,hn] using actualPlacementWord_header_measurable v.1.1 v.2
      · simpa [lateLetterNumber,hv,h0,hn] using (measurable_const : Measurable fun _ : RawAugmentedPlacement b=>0)

theorem lateLetterReference_post_measurable (v : LiveLetter put r) (n : ℕ)
    (q : StrictlyLiveRank put r) (code : Option ℕ→ℕ) :
    Measurable (fun z=>code (lateLetterReference put r z v n q)) := by
  classical
  by_cases hv : (put v.1.1).1<r.1
  · simp only [lateLetterReference,hv,ite_true]
    exact measurable_const
  · by_cases h : v.1.1.1=0 ∨ n=0
    · simp only [lateLetterReference,hv,ite_false,h,ite_true]
      exact measurable_const
    · simp only [lateLetterReference,hv,ite_false,h,actualPlacementWord]
      exact (measurable_of_countable
        (fun k : ℕ=>code (optionalEarlierCode put r (pathRefDecode v.1.1 k) q))).comp
          (actualPlacementWord_rawTerm_measurable v.1.1 v.2 (n-1))

theorem lateLetter_compare_same_rank (hi : StrictMono put)
    (hPaths : ∀ q : Rank b,0<q.1 → put q=r → q∈pathRanks)
    (x y : RawAugmentedPlacement b) (v w : LiveLetter put r) (he : v.1.1=w.1.1) :
    ((∀ n,lateLetterNumber put pathRanks r x v n=lateLetterNumber put pathRanks r y w n) ∧
      ∀ (n : ℕ) (q : StrictlyLiveRank put r),
        OptionalLetterMatch (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) q.1
          (lateLetterReference put r x v n q) (lateLetterReference put r y w n q)) ↔
      liveLetterMatch put (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) r v w := by
  classical
  rcases v with ⟨⟨q,hq⟩,i⟩
  rcases w with ⟨⟨d,hd⟩,j⟩
  change q=d at he
  subst d
  let v : LiveLetter put r := (⟨q,hq⟩,i)
  let w : LiveLetter put r := (⟨q,hq⟩,j)
  let U := interpretedPlacement pathRanks x
  let V := interpretedPlacement pathRanks y
  change ((∀ n,lateLetterNumber put pathRanks r x v n=lateLetterNumber put pathRanks r y w n) ∧
    ∀ (n : ℕ) (p : StrictlyLiveRank put r),OptionalLetterMatch U V p.1
      (lateLetterReference put r x v n p) (lateLetterReference put r y w n p)) ↔
    q=q ∧ placementLetterEq U V q i j
  simp only [eq_self,true_and]
  by_cases hOld : (put q).1<r.1
  · constructor
    · intro H
      have h := H.2 0 ⟨q,hOld⟩
      simpa [lateLetterReference,v,w,hOld,OptionalLetterMatch] using h
    · intro H
      refine ⟨fun n=>by simp [lateLetterNumber,v,w,hOld],fun n p=>?_⟩
      by_cases h : n=0 ∧ q=p.1
      · have H' : placementLetterEq U V p.1 i j := h.2 ▸ H
        simpa [lateLetterReference,v,w,h.1,h.2,p.2,OptionalLetterMatch] using H'
      · simp [lateLetterReference,v,w,hOld,h,OptionalLetterMatch]
  · have hnew : put q=r := Subtype.ext (le_antisymm hq (le_of_not_gt hOld))
    by_cases h0 : q.1=0
    · have hEmpty : IsEmpty (Before q) := ⟨fun n=>not_lt_zero (n.2.trans_eq h0)⟩
      rw [placementLetter_first_iff_bits hEmpty]
      constructor
      · intro H
        funext n
        have h := H.1 n
        change U q i (n,[])=V q j (n,[])
        simp only [lateLetterNumber,v,w,hOld,ite_false,h0,ite_true] at h
        change (if U q i (n,[]) then (1:ℕ) else 0)=(if V q j (n,[]) then 1 else 0) at h
        cases h₁ : U q i (n,[]) <;> cases h₂ : V q j (n,[]) <;> simp_all
      · intro H
        refine ⟨fun n=>?_,fun n r'=>?_⟩
        have he := congrFun H n
        · simpa only [lateLetterNumber,v,w,hOld,ite_false,h0,ite_true] using
            congrArg (fun v : Bool=>if v then (1:ℕ) else 0) he
        · simp [lateLetterReference,v,w,hOld,h0,OptionalLetterMatch]
    · have hPath := hPaths q (zero_lt_iff.mpr h0) hnew
      rw [show placementLetterEq U V q i j ↔ _ from interpretedPlacement_word_compare pathRanks x y hPath i j]
      constructor
      · intro H
        refine ⟨?_,fun n=>?_⟩
        · simpa [lateLetterNumber,v,w,hOld,h0] using H.1 0
        · apply (optionalEarlierCode_compare put r hi hnew U V _ _).1
          intro r'
          have h := H.2 (n+1) r'
          simpa [lateLetterReference,v,w,hOld,h0] using h
      · rintro ⟨H,K⟩
        refine ⟨fun n=>?_,fun n p=>?_⟩
        · by_cases hn : n=0
          · simpa [lateLetterNumber,v,w,hOld,h0,hn] using H
          · simp [lateLetterNumber,v,w,hOld,h0,hn]
        · cases n with
          | zero => simp [lateLetterReference,v,w,hOld,h0,OptionalLetterMatch]
          | succ n =>
            have h := (optionalEarlierCode_compare put r hi hnew U V _ _).2 (K n) p
            simpa [lateLetterReference,v,w,hOld,h0] using h

end LimitReadout
#print axioms lateLetter_compare_same_rank

/-- Occurrence indices of a fixed countable agenda can be put into
separate actual late rungs, each at or above its own source-rank bound. -/
structure LateRungAgenda {a : Ordinal.{u}} (r : Rank a) (ladder : ℕ→Before r)
    (γ : Ordinal.{u}) (Task : Type v) (need : Task→Before r) where
  slot : Task→ℕ
  injective : Injective slot
  free : ∀ t,γ≤(ladder (slot t)).1.1
  enough : ∀ t,(need t).1.1≤(ladder (slot t)).1.1

def lateRungAgendaOfCountable {a γ : Ordinal.{u}} {r : Rank a}
    (ladder : ℕ→Before r) (inc : StrictMono fun n=>(ladder n).1.1)
    (cof : ∀ q<r.1,∃ n,q≤(ladder n).1.1) (hγ : γ<r.1)
    {Task : Type v} [Countable Task] (need : Task→Before r) : LateRungAgenda r ladder γ Task need := by
  classical
  let code := Classical.choose (Countable.exists_injective_nat Task)
  have hi : Injective code := Classical.choose_spec (Countable.exists_injective_nat Task)
  let bound (m : ℕ) : Ordinal.{u} :=
    if h : ∃ t,code t=m then max γ (need h.choose).1.1 else γ
  have hb (m : ℕ) : bound m<r.1 := by
    unfold bound
    split
    · exact max_lt_iff.mpr ⟨hγ,(need _).2⟩
    · exact hγ
  let raw (m : ℕ) : ℕ := (cof (bound m) (hb m)).choose
  have hraw (m : ℕ) : bound m≤(ladder (raw m)).1.1 := (cof (bound m) (hb m)).choose_spec
  let place (t : Task) : ℕ := increaseIndices raw (code t)
  have hle (t : Task) : max γ (need t).1.1≤(ladder (place t)).1.1 := by
    have h : ∃ p,code p=code t := ⟨t,rfl⟩
    have z := hi h.choose_spec
    have he : bound (code t)=max γ (need t).1.1 := by
      unfold bound
      rw [dite_eq_left h,z]
    rw [←he]
    exact (hraw _).trans (inc.monotone (le_increaseIndices raw (code t)))
  exact ⟨place,(increaseIndices_mono raw).injective.comp hi,
    fun t=>(le_max_left _ _).trans (hle t),fun t=>(le_max_right _ _).trans (hle t)⟩

def printedLateAgenda {L : LadderSystem.{u}} {a γ : Ordinal.{u}} (_S : PrintedSchedule L a)
    (hc : Countable (Iio a)) {r : Rank a} (hr : IsSuccLimit r.1) (hγ : γ<r.1)
    {Task : Type v} [Countable Task] (need : Task→Before r) :
    LateRungAgenda r (scheduleLadder L r hr) γ Task need :=
  lateRungAgendaOfCountable _ (L.increasing r.1 hr)
    (L.cofinal r.1 hr (countableOrdinalDown hc r.2.le)) hγ need

section Packing
variable {a γ : Ordinal.{u}} {r : Rank a} {ladder : ℕ→Before r}
    {Task : Type v} {need : Task→Before r} (A : LateRungAgenda r ladder γ Task need)
    {X : Type w} [MeasurableSpace X]

def LateRungAgenda.pack (digit : Task→X→ℕ) (x : X) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ t,A.slot t=n then digit h.choose x else 0

theorem LateRungAgenda.pack_read (digit : Task→X→ℕ) (x : X) (t : Task) :
    A.pack digit x (A.slot t)=digit t x := by
  classical
  let h : ∃ k,A.slot k=A.slot t := ⟨t,rfl⟩
  have he := A.injective h.choose_spec
  rw [LateRungAgenda.pack,dite_eq_left h,he]

theorem LateRungAgenda.pack_on_old (digit : Task→X→ℕ) (x : X) (n : ℕ)
    (hn : (ladder n).1.1<γ) : A.pack digit x n=0 := by
  classical
  have h : ¬ ∃ t,A.slot t=n := by
    rintro ⟨t,rfl⟩
    exact (not_le_of_gt hn) (A.free t)
  rw [LateRungAgenda.pack,dite_eq_right h]

theorem LateRungAgenda.pack_measurable (digit : Task→X→ℕ) (h : ∀ t,Measurable (digit t)) :
    Measurable (A.pack digit) := by
  classical
  apply measurable_pi_iff.2
  intro n
  by_cases ht : ∃ t,A.slot t=n
  · simpa [LateRungAgenda.pack,ht] using h ht.choose
  · simp [LateRungAgenda.pack,ht]

theorem LateRungAgenda.pack_compare (R : ℕ→ℕ→ℕ→Prop)
    (h0 : ∀ n,γ≤(ladder n).1.1 → R n 0 0)
    (p q : Task→X→ℕ) (x y : X) :
    (∀ n,γ≤(ladder n).1.1 → R n (A.pack p x n) (A.pack q y n)) ↔
      ∀ t,R (A.slot t) (p t x) (q t y) := by
  constructor
  · intro h t
    simpa only [A.pack_read] using h (A.slot t) (A.free t)
  · intro h n hn
    classical
    by_cases H : ∃ t,A.slot t=n
    · obtain ⟨t,rfl⟩ := H
      simpa only [A.pack_read] using h t
    · simpa only [LateRungAgenda.pack,dite_eq_right H] using h0 n hn

end Packing
#print axioms printedLateAgenda
#print axioms LateRungAgenda.pack_compare
section PhysicalPackedLimit
variable {a b γ : Ordinal.{u}} (put : Rank b→Rank a) [Countable (Rank b)]
    (pathRanks : Set (Rank b)) {r : Rank a} (ladder : ℕ→Before r)
    (hγ : γ<r.1)

abbrev LimitPlacementTask :=
  Unit ⊕ ((ℕ×ℕ) ⊕ ((ℕ×ℕ) × StrictlyLiveRank put r))

def limitTaskNeed : LimitPlacementTask (r:=r) put→Before r
  | .inl _ => ⟨⟨γ,hγ.trans r.2⟩,hγ⟩
  | .inr (.inl _) => ⟨⟨γ,hγ.trans r.2⟩,hγ⟩
  | .inr (.inr (_,q)) => ⟨put q.1,q.2⟩

def limitRosterHeader (s : LiveSymbol put r) : ℕ :=
  Nat.pair s.1 (Classical.choose (Countable.exists_injective_nat (List (Rank b)))
    (s.2.map (fun v=>v.1.1)))

theorem limitRosterHeader_eq (s t : LiveSymbol put r) :
    limitRosterHeader put s=limitRosterHeader put t ↔
      s.1=t.1 ∧ s.2.map (fun v=>v.1.1)=t.2.map (fun v=>v.1.1) := by
  unfold limitRosterHeader
  rw [Nat.pair_eq_pair]
  exact and_congr_right (fun _=>
    (Classical.choose_spec (Countable.exists_injective_nat (List (Rank b))) |>.eq_iff))

theorem liveSymbolMatch_header (x y : RawPlacementPresentation b) (s t : LiveSymbol put r)
    (h : liveSymbolMatch put x y r s t) : limitRosterHeader put s=limitRosterHeader put t := by
  apply (limitRosterHeader_eq put s t).2
  refine ⟨h.1,?_⟩
  apply List.ext_get
  · simpa using h.2.length_eq
  · intro n hn hm
    simp only [List.get_eq_getElem,List.getElem_map]
    exact (h.2.get (by simpa using hn) (by simpa using hm)).1

def limitOptionalToken (q : StrictlyLiveRank put r) (s : Rank a)
    (h : (put q.1).1≤s.1) : Option ℕ→LiveSymbol put s
  | none => (0,[])
  | some n => (1,[(⟨q.1,h⟩,n)])

theorem limitOptionalToken_compare (x y : RawPlacementPresentation b)
    (q : StrictlyLiveRank put r) (s : Rank a) (h : (put q.1).1≤s.1)
    (i j : Option ℕ) :
    liveSymbolMatch put x y s (limitOptionalToken put q s h i) (limitOptionalToken put q s h j) ↔
      OptionalLetterMatch x y q.1 i j := by
  cases i <;> cases j <;> simp [limitOptionalToken,OptionalLetterMatch,liveSymbolMatch,
    liveLetterMatch,List.forall₂_cons]

variable (A : LateRungAgenda r ladder γ (LimitPlacementTask (r:=r) put) (limitTaskNeed put hγ))

def limitPlacementDigit (s : LiveSymbol put r) (req : LimitPlacementTask (r:=r) put)
    (z : RawAugmentedPlacement b) : ℕ := by
  classical
  let stage := (ladder (A.slot req)).1
  rcases req with _ | ⟨k,n⟩ | ⟨⟨k,n⟩,q⟩
  · exact liveEncode put stage (limitRosterHeader put s,[])
  · exact liveEncode put stage (if h : k<s.2.length then
      lateLetterNumber put pathRanks r z (s.2.get ⟨k,h⟩) n else 0,[])
  · have hw : (put q.1).1≤stage.1 := A.enough (.inr (.inr ((k,n),q)))
    exact liveEncode put stage (limitOptionalToken put q stage hw (if h : k<s.2.length then
      lateLetterReference put r z (s.2.get ⟨k,h⟩) n q else none))

theorem limitPlacementDigit_measurable (s : LiveSymbol put r) (req : LimitPlacementTask (r:=r) put) :
    Measurable (limitPlacementDigit put pathRanks ladder hγ A s req) := by
  classical
  change Measurable (fun x=>limitPlacementDigit put pathRanks ladder hγ A s req x)
  rcases req with _ | ⟨k,n⟩ | ⟨⟨k,n⟩,q⟩
  · exact measurable_const
  · by_cases hk : k<s.2.length
    · simp only [limitPlacementDigit,dite_eq_left hk]
      exact (measurable_of_countable
        (fun i : ℕ=>liveEncode put (ladder (A.slot (.inr (.inl (k,n))))).1 (i,[]))).comp
          (lateLetterNumber_measurable put pathRanks r _ _)
    · simp only [limitPlacementDigit,dite_eq_right hk]
      exact measurable_const
  · by_cases hk : k<s.2.length
    · simp only [limitPlacementDigit,dite_eq_left hk]
      exact lateLetterReference_post_measurable put r (s.2.get ⟨k,hk⟩) n q
        (fun opt=>liveEncode put (ladder (A.slot (.inr (.inr ((k,n),q))))).1
          (limitOptionalToken put q (ladder (A.slot (.inr (.inr ((k,n),q))))).1
            (A.enough (.inr (.inr ((k,n),q)))) opt))
    · simp only [limitPlacementDigit,dite_eq_right hk]
      exact measurable_const

theorem limitPlacementTask_compare (x y : RawAugmentedPlacement b) (s t : LiveSymbol put r)
    (hPaths : ∀ q : Rank b,0<q.1 → put q=r → q∈pathRanks) (hi : StrictMono put) :
    (∀ req : LimitPlacementTask (r:=r) put,
      scheduledAlphabetRel put (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y)
        (ladder (A.slot req)).1 (limitPlacementDigit put pathRanks ladder hγ A s req x)
          (limitPlacementDigit put pathRanks ladder hγ A t req y)) ↔
     liveSymbolMatch put (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) r s t := by
  let U := interpretedPlacement pathRanks x
  let V := interpretedPlacement pathRanks y
  have header :
      scheduledAlphabetRel put U V (ladder (A.slot (.inl ()))).1
        (limitPlacementDigit put pathRanks ladder hγ A s (.inl ()) x)
        (limitPlacementDigit put pathRanks ladder hγ A t (.inl ()) y) ↔
        limitRosterHeader put s=limitRosterHeader put t := by
    simp only [limitPlacementDigit,scheduledAlphabetRel_encode,liveSymbolMatch]
    exact and_iff_left List.Forall₂.nil
  have number (k n : ℕ) :
      scheduledAlphabetRel put U V (ladder (A.slot (.inr (.inl (k,n))))).1
        (limitPlacementDigit put pathRanks ladder hγ A s (.inr (.inl (k,n))) x)
        (limitPlacementDigit put pathRanks ladder hγ A t (.inr (.inl (k,n))) y) ↔
      (if hs : k<s.2.length then lateLetterNumber put pathRanks r x (s.2.get ⟨k,hs⟩) n else 0)=
      (if ht : k<t.2.length then lateLetterNumber put pathRanks r y (t.2.get ⟨k,ht⟩) n else 0) := by
    simp only [limitPlacementDigit,scheduledAlphabetRel_encode,liveSymbolMatch]
    exact and_iff_left List.Forall₂.nil
  have ref (k n : ℕ) (q : StrictlyLiveRank put r) :
      scheduledAlphabetRel put U V (ladder (A.slot (.inr (.inr ((k,n),q))))).1
        (limitPlacementDigit put pathRanks ladder hγ A s (.inr (.inr ((k,n),q))) x)
        (limitPlacementDigit put pathRanks ladder hγ A t (.inr (.inr ((k,n),q))) y) ↔
      OptionalLetterMatch U V q.1
        (if hs : k<s.2.length then lateLetterReference put r x (s.2.get ⟨k,hs⟩) n q else none)
        (if ht : k<t.2.length then lateLetterReference put r y (t.2.get ⟨k,ht⟩) n q else none) := by
    simp only [limitPlacementDigit,scheduledAlphabetRel_encode]
    exact limitOptionalToken_compare put U V q _ _ _ _
  constructor
  · intro H
    obtain ⟨hTag,hList⟩ := (limitRosterHeader_eq put s t).1 (header.1 (H (.inl ())))
    have hLen : s.2.length=t.2.length := by simpa only [List.length_map] using congrArg List.length hList
    refine ⟨hTag,List.forall₂_of_length_eq_of_get hLen (fun k hs ht=>?_ )⟩
    have he : (s.2.get ⟨k,hs⟩).1.1=(t.2.get ⟨k,ht⟩).1.1 := by
      have h' : List.Forall₂ Eq (s.2.map (fun v=>v.1.1)) (t.2.map (fun v=>v.1.1)) :=
        hList ▸ List.forall₂_refl (Rₐ:=Eq) _
      have hGet := h'.get (by simpa only [List.length_map] using hs) (by simpa only [List.length_map] using ht)
      simpa only [List.get_eq_getElem,List.getElem_map] using hGet
    apply (lateLetter_compare_same_rank put pathRanks r hi hPaths x y _ _ he).1
    refine ⟨fun n=>?_,fun n q=>?_⟩
    · simpa only [dite_eq_left hs,dite_eq_left ht] using (number k n).1 (H (.inr (.inl (k,n))))
    · simpa only [dite_eq_left hs,dite_eq_left ht] using (ref k n q).1 (H (.inr (.inr ((k,n),q))))
  · intro H req
    rcases req with ⟨⟩ | ⟨k,n⟩ | ⟨⟨k,n⟩,q⟩
    · exact header.2 (liveSymbolMatch_header put U V s t H)
    · apply (number k n).2
      by_cases hs : k<s.2.length
      · have ht : k<t.2.length := H.2.length_eq ▸ hs
        have h := H.2.get hs ht
        exact (by simpa only [dite_eq_left hs,dite_eq_left ht] using
          ((lateLetter_compare_same_rank put pathRanks r hi hPaths x y _ _ h.1).2 h).1 n)
      · have ht : ¬ k<t.2.length := H.2.length_eq ▸ hs
        simp only [dite_eq_right hs,dite_eq_right ht]
    · apply (ref k n q).2
      by_cases hs : k<s.2.length
      · have ht : k<t.2.length := H.2.length_eq ▸ hs
        have h := H.2.get hs ht
        exact (by simpa only [dite_eq_left hs,dite_eq_left ht] using
          ((lateLetter_compare_same_rank put pathRanks r hi hPaths x y _ _ h.1).2 h).2 n q)
      · have ht : ¬ k<t.2.length := H.2.length_eq ▸ hs
        simp only [dite_eq_right hs,dite_eq_right ht,OptionalLetterMatch]

def limitPlacementPath (z : RawAugmentedPlacement b) (s : ℕ) : ℕ→ℕ :=
  A.pack (limitPlacementDigit put pathRanks ladder hγ A (liveDecode put r s)) z

theorem limitPlacementPath_measurable (s : ℕ) :
    Measurable (fun z=>limitPlacementPath put pathRanks ladder hγ A z s) :=
  A.pack_measurable _ (limitPlacementDigit_measurable put pathRanks ladder hγ A _)

theorem limitPlacementPath_old (z : RawAugmentedPlacement b) (s n : ℕ)
    (hn : (ladder n).1.1<γ) : limitPlacementPath put pathRanks ladder hγ A z s n=0 :=
  A.pack_on_old _ _ _ hn

theorem limitPlacementPath_compare (x y : RawAugmentedPlacement b) (s t : ℕ)
    (hPaths : ∀ q : Rank b,0<q.1 → put q=r → q∈pathRanks) (hi : StrictMono put) :
    (∀ n,γ≤(ladder n).1.1 →
      scheduledAlphabetRel put (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y)
        (ladder n).1 (limitPlacementPath put pathRanks ladder hγ A x s n)
        (limitPlacementPath put pathRanks ladder hγ A y t n)) ↔
    scheduledAlphabetRel put (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) r s t := by
  unfold limitPlacementPath
  exact (A.pack_compare _ (fun n _=>scheduledAlphabetRel_zero put _ _ (ladder n).1) _ _ x y).trans
    (limitPlacementTask_compare put pathRanks ladder hγ A x y _ _ hPaths hi)
end PhysicalPackedLimit
#print axioms limitPlacementPath_compare
#print axioms limitPlacementPath_measurable

/-- Local comparisons for a countable symbol alphabet on the actual atlas.
A limit compares packed digits only at free rungs; old rungs keep the
literal zero branch of the specified raw pre. -/
structure AnchoredLocalAlphabet {a : Ordinal.{u}} (D : DiagramSpec a)
    (At : AddressAtlas D) (γ : Ordinal.{u}) (Z : Type v) [MeasurableSpace Z] where
  rel : Rank a → Z → Z → ℕ → ℕ → Prop
  seed : Rank a → Z → ℕ → ℕ → Bool
  row : (r : Rank a) → Before r → Z → ℕ → ℕ → Bool
  path : Rank a → Z → ℕ → ℕ → ℕ
  seedMeasured : ∀ r s, Measurable fun x=>seed r x s
  rowMeasured : ∀ r p s, Measurable fun x=>row r p x s
  pathMeasured : ∀ r s, Measurable fun x=>path r x s
  default_agrees : ∀ r x y, rel r x y 0 0
  seed_compare : ∀ r : Rank a, r.1=γ → ∀ x y s t, seed r x s=seed r y t ↔ rel r x y s t
  row_compare : ∀ (r : Rank a) (p : Before r) (h : p.1.1+1=r.1) (pa : Option (ParentSpec r)),
    D.shape r = .successor p h pa → γ < r.1 →
    ∀ (x y : Z) (s t : ℕ) (V : ℕ→ℕ→Prop),
    (∀ i j, V (At.canon p.1 i) (At.canon p.1 j) ↔ rel p.1 x y i j) →
    (neighborEq V (row r p x s) (row r p y t) ↔ rel r x y s t)
  path_old : ∀ (r : Rank a) hl ladder code,
    D.shape r = .limit hl ladder code → γ < r.1 →
    ∀ (x : Z) s n, (ladder n).1.1 < γ → path r x s n=0
  path_compare : ∀ (r : Rank a) hl ladder code,
    D.shape r = .limit hl ladder code → γ < r.1 →
    ∀ (x y : Z) s t,
    (∀ n, γ≤(ladder n).1.1 →
      rel (ladder n).1 x y (path r x s n) (path r y t n)) ↔ rel r x y s t

section PhysicalComparison
variable {a γ : Ordinal.{u}} {D : DiagramSpec a} {At : AddressAtlas D}
    {Z : Type v} [MeasurableSpace Z] (B : AnchoredLocalAlphabet D At γ Z)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀)

def AnchoredLocalAlphabet.late {r : Rank a} (S : Shape r) (x : Z) (s : ℕ) : S.Entry :=
  match S with
  | .base _ => fun _=>false
  | .successor p _ _ => B.row r p x s
  | .limit _ _ _ => B.path r x s

theorem AnchoredLocalAlphabet.late_measurable {r : Rank a} (S : Shape r) (s : ℕ) :
    Measurable (fun x=>B.late S x s) := by
  cases S with
  | base => exact measurable_const
  | successor p _ _ => exact B.rowMeasured r p s
  | limit => exact B.pathMeasured r s

def AnchoredLocalAlphabet.place (x : Z) : Diagram D := fun r i=>by
  classical
  let s := At.slot r i
  exact if h : r.1<γ then x₀ r i
    else if e : r.1=γ then seedEntry D x₀ (D.shape r) (G r e) (B.seed r x s)
    else B.late (D.shape r) x s

theorem AnchoredLocalAlphabet.place_measurable : Measurable (B.place x₀ G) := by
  classical
  apply measurable_pi_iff.2
  intro r
  apply measurable_pi_iff.2
  intro i
  unfold AnchoredLocalAlphabet.place
  by_cases h : r.1<γ
  · simp only [h,dite_true]
    exact measurable_const
  · by_cases e : r.1=γ
    · simp only [e,lt_irrefl,dite_false,dite_true]
      exact (seedEntry_measurable D x₀ _ _).comp (B.seedMeasured r _)
    · simp only [h,dite_false,e]
      exact B.late_measurable _ _

theorem AnchoredLocalAlphabet.place_old (x : Z) (r : Rank a) (hr : r.1<γ) :
    B.place x₀ G x r=x₀ r := by
  funext i
  simp [AnchoredLocalAlphabet.place,hr]

theorem AnchoredLocalAlphabet.vertex_old (x y : Z) (r : Rank a) (hr : r.1<γ)
    (i j : ℕ) :
    vertexEq D (B.place x₀ G x) (B.place x₀ G y) r i j ↔ vertexEq D x₀ x₀ r i j :=
  vertexEq_dependsOnPrefix D _ _ _ _ r
    (fun s hs=>B.place_old x₀ G x s (hs.trans_lt hr))
    (fun s hs=>B.place_old x₀ G y s (hs.trans_lt hr)) i j

theorem AnchoredLocalAlphabet.seed_vertex (x y : Z) (r : Rank a) (e : r.1=γ) (i j : ℕ) :
    vertexEq D (B.place x₀ G x) (B.place x₀ G y) r i j ↔
      B.rel r x y (At.slot r i) (At.slot r j) ∧
        ParentAgreement D (B.place x₀ G x) (B.place x₀ G y) r i j := by
  let U := B.place x₀ G x
  let V := B.place x₀ G y
  have hv : (fun p : Before r=>vertexEq D U V p.1) =
      (fun p : Before r=>vertexEq D x₀ x₀ p.1) := by
    funext p m n
    exact propext (B.vertex_old x₀ G x y p.1 (p.2.trans_eq e) m n)
  rw [vertexEq_unfold,parentAgreement_eq,hv]
  have hx : U r i=seedEntry D x₀ (D.shape r) (G r e) (B.seed r x (At.slot r i)) := by
    simp [U,AnchoredLocalAlphabet.place,e]
  have hy : V r j=seedEntry D x₀ (D.shape r) (G r e) (B.seed r y (At.slot r j)) := by
    simp [V,AnchoredLocalAlphabet.place,e]
  change shapeEq (D.shape r) (fun p=>vertexEq D x₀ x₀ p.1) (U r i) (V r j) i j ↔ _
  rw [hx,hy,seedEntry_compare]
  exact and_congr (B.seed_compare r e x y _ _) Iff.rfl

theorem AnchoredLocalAlphabet.limit_compare_physical (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Z) (r : Rank a) (hγ : γ<r.1)
    (hl : IsSuccLimit r.1) (ladder : ℕ→Before r)
    (code : ∀ n, (Fin (n+1)→ℕ)≃ℕ) (E : D.shape r=.limit hl ladder code)
    (s t : ℕ)
    (hv : ∀ n, γ≤(ladder n).1.1 → ∀ i j,
      vertexEq D (B.place x₀ G x) (B.place x₀ G y) (ladder n).1 i j ↔
        B.rel (ladder n).1 x y (At.slot (ladder n).1 i) (At.slot (ladder n).1 j) ∧
          ParentAgreement D (B.place x₀ G x) (B.place x₀ G y) (ladder n).1 i j) :
    (∀ n, vertexEq D (B.place x₀ G x) (B.place x₀ G y) (ladder n).1
      (prefixRead n (code n) (B.path r x s)) (prefixRead n (code n) (B.path r y t))) ↔
      B.rel r x y s t := by
  let U := B.place x₀ G x
  let V := B.place x₀ G y
  let p := B.path r x s
  let q := B.path r y t
  let i n := prefixRead n (code n) p
  let j n := prefixRead n (code n) q
  have hmono (m n : ℕ) (hmn : m≤n) : (ladder m).1.1≤(ladder n).1.1 := by
    induction n with
    | zero => rw [Nat.eq_zero_of_le_zero hmn]
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with he|he
      · rw [he]
      have pr := parentRef_rankLt D _ _ _ _ (At.pathParentSucc r hl ladder code E p n)
      exact (ih (Nat.le_of_lt_succ he)).trans pr.le
  have old (n : ℕ) (hn : (ladder n).1.1<γ) :
      vertexEq D U V (ladder n).1 (i n) (j n) := by
    have he : i n=j n := by
      apply congrArg (code n)
      funext k
      have hn' := (hmono k.1 n (Nat.le_of_lt_succ k.2)).trans_lt hn
      exact (B.path_old r hl ladder code E hγ x s k.1 hn').trans
        (B.path_old r hl ladder code E hγ y t k.1 hn').symm
    rw [he]
    exact (B.vertex_old x₀ G x y _ hn _ _).2
      ((readsFullVertex L hc D _).equivalence.refl (x₀,j n))
  have hs (n : ℕ) : At.slot (ladder n).1 (i n)=p n := At.pathSlot r hl ladder code E p n
  have ht (n : ℕ) : At.slot (ladder n).1 (j n)=q n := At.pathSlot r hl ladder code E q n
  change (∀ n,vertexEq D U V (ladder n).1 (i n) (j n)) ↔ _
  constructor
  · intro H
    apply (B.path_compare r hl ladder code E hγ x y s t).1
    intro n hn
    have hh := ((hv n hn _ _).1 (H n)).1
    rwa [hs,ht] at hh
  · intro H n
    have hh := (B.path_compare r hl ladder code E hγ x y s t).2 H
    induction n with
    | zero =>
      rcases lt_or_ge (ladder 0).1.1 γ with hn|hn
      · exact old _ hn
      · refine (hv _ hn _ _).2 ⟨by simpa only [hs,ht] using hh _ hn,?_⟩
        unfold ParentAgreement
        rw [At.pathParentZero r hl ladder code E p,At.pathParentZero r hl ladder code E q]
        trivial
    | succ n ih =>
      rcases lt_or_ge (ladder (n+1)).1.1 γ with hn|hn
      · exact old _ hn
      · refine (hv _ hn _ _).2 ⟨by simpa only [hs,ht] using hh _ hn,?_⟩
        unfold ParentAgreement
        rw [At.pathParentSucc r hl ladder code E p n,At.pathParentSucc r hl ladder code E q n]
        exact ⟨rfl,ih⟩

theorem AnchoredLocalAlphabet.vertex_normal (L : LadderSystem.{u}) (hc : Countable (Iio a))
    (x y : Z) : ∀ (r : Rank a), γ≤r.1 →
      (∀ i j,vertexEq D (B.place x₀ G x) (B.place x₀ G y) r i j ↔
        B.rel r x y (At.slot r i) (At.slot r j) ∧
          ParentAgreement D (B.place x₀ G x) (B.place x₀ G y) r i j) ∧
      (∀ i j,vertexEq D (B.place x₀ G x) (B.place x₀ G y) r (At.canon r i) (At.canon r j) ↔
        B.rel r x y i j) := by
  have wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hr
    let U := B.place x₀ G x
    let V := B.place x₀ G y
    have H (i j : ℕ) : vertexEq D U V r i j ↔
        B.rel r x y (At.slot r i) (At.slot r j) ∧ ParentAgreement D U V r i j := by
      rcases hr.eq_or_lt with e | hg
      · exact B.seed_vertex x₀ G x y r e.symm i j
      · let s := At.slot r i
        let t := At.slot r j
        rw [vertexEq_unfold,parentAgreement_eq]
        have hx : U r i=B.late (D.shape r) x s := by
          simp [U,AnchoredLocalAlphabet.place,hg.not_gt,hg.ne',s]
        have hy : V r j=B.late (D.shape r) y t := by
          simp [V,AnchoredLocalAlphabet.place,hg.not_gt,hg.ne',t]
        change shapeEq (D.shape r) (fun p=>vertexEq D U V p.1) (U r i) (V r j) i j ↔ _
        rw [hx,hy]
        have hLocal (S : Shape r) (he : D.shape r=S) :
            shapeEq S (fun p=>vertexEq D U V p.1) (B.late S x s) (B.late S y t) i j ↔
              B.rel r x y s t ∧ parentEq (fun p=>vertexEq D U V p.1) (parentSpec S) i j := by
          cases S with
          | base hz => exact (not_lt_zero (hg.trans_eq hz)).elim
          | successor p hp pa =>
            have hγp : γ≤p.1.1 := Order.lt_succ_iff.1 (by rwa [Order.succ_eq_add_one,hp])
            exact and_congr (B.row_compare r p hp pa he hg x y s t (vertexEq D U V p.1)
              (ih p.1 p.2 hγp).2) Iff.rfl
          | limit hl ladder code =>
            rw [and_iff_left (show parentEq (fun p=>vertexEq D U V p.1)
              (parentSpec (.limit hl ladder code)) i j from trivial)]
            exact B.limit_compare_physical x₀ G L hc x y r hg hl ladder code he s t
              (fun n hn=>(ih (ladder n).1 (ladder n).2 hn).1)
        exact hLocal _ rfl
    refine ⟨H,fun i j=>?_⟩
    rw [H,At.readCanon,At.readCanon]
    have hp : ParentAgreement D U V r (At.canon r i) (At.canon r j) :=
      canonical_parent_agreement D At U V r _ _ (fun p=>by
        rcases lt_or_ge p.1.1 γ with hp|hp
        · exact (B.vertex_old x₀ G x y p.1 hp _ _).2
            ((readsFullVertex L hc D _).equivalence.refl (x₀,At.canon p.1 0))
        · exact ((ih p.1 p.2 hp).2 0 0).2 (B.default_agrees _ _ _))
    exact and_iff_left hp

def RawRosterLe {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D) (r : Rank a) : Prop :=
  ∀ i,∃ j,vertexEq D x y r i j

def AnchoredLocalAlphabet.symbolsLe (x y : Z) (r : Rank a) : Prop :=
  ∀ i,∃ j,B.rel r x y i j

theorem AnchoredLocalAlphabet.raw_roster_le_of_symbols (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Z) (r : Rank a)
    (h : ∀ s : Rank a,s.1≤r.1 → γ≤s.1 → B.symbolsLe x y s) :
    RawRosterLe D (B.place x₀ G x) (B.place x₀ G y) r := by
  have wf : WellFounded (fun r s : Rank a=>r.1<s.1) := InvImage.wf Subtype.val wellFounded_lt
  induction r using wf.induction with
  | h r ih =>
    intro i
    rcases lt_or_ge r.1 γ with hr|hr
    · exact ⟨i,(B.vertex_old x₀ G x y r hr i i).2
        ((readsFullVertex L hc D r).equivalence.refl (x₀,i))⟩
    obtain ⟨t,ht⟩ := h r le_rfl hr (At.slot r i)
    have hv := (B.vertex_normal x₀ G L hc x y r hr).1
    cases E : parentSpec (D.shape r) with
    | none =>
      refine ⟨At.canon r t,(hv _ _).2 ⟨by simpa only [At.readCanon] using ht,?_⟩⟩
      unfold ParentAgreement
      rw [At.canonicalParent,E]
      unfold parentRef
      rw [E]
      trivial
    | some p =>
      obtain ⟨k,hk⟩ := ih p.rank.1 p.rank.2
        (fun s hs hg=>h s (hs.trans p.rank.2.le) hg) (p.parent i)
      obtain ⟨j,hj,hp⟩ := At.under r p E k t
      refine ⟨j,(hv _ _).2 ⟨by simpa only [hj] using ht,?_⟩⟩
      unfold ParentAgreement
      rw [hp]
      unfold parentRef
      rw [E]
      exact ⟨rfl,hk⟩

theorem AnchoredLocalAlphabet.symbols_of_raw_roster_le (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Z) (r : Rank a) (hr : γ≤r.1)
    (h : RawRosterLe D (B.place x₀ G x) (B.place x₀ G y) r) :
    B.symbolsLe x y r := by
  intro i
  obtain ⟨j,hj⟩ := h (At.canon r i)
  have hh := ((B.vertex_normal x₀ G L hc x y r hr).1 _ _ |>.1 hj).1
  rw [At.readCanon] at hh
  exact ⟨_,hh⟩

theorem AnchoredLocalAlphabet.first_difference_transport (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Z) (r : Rank a) (hr : γ≤r.1)
    (hBefore : ∀ s : Rank a,s.1<r.1 → γ≤s.1 → B.symbolsLe x y s ∧ B.symbolsLe y x s) :
    Prefix D r.1 (B.place x₀ G x) (B.place x₀ G y) ∧
      (RawRosterLe D (B.place x₀ G x) (B.place x₀ G y) r ↔ B.symbolsLe x y r) ∧
      (RawRosterLe D (B.place x₀ G y) (B.place x₀ G x) r ↔ B.symbolsLe y x r) := by
  have A (z w : Z) (hh : ∀ s : Rank a,s.1<r.1 → γ≤s.1 → B.symbolsLe z w s) :
      RawRosterLe D (B.place x₀ G z) (B.place x₀ G w) r ↔ B.symbolsLe z w r :=
    ⟨B.symbols_of_raw_roster_le x₀ G L hc z w r hr,fun h=>
      B.raw_roster_le_of_symbols x₀ G L hc z w r (fun s hs hg=>by
        rcases hs.lt_or_eq with ht | ht
        · exact hh s ht hg
        · have e : s=r := Subtype.ext ht
          subst s
          exact h)⟩
  refine ⟨?_,A x y fun s hs hg=>(hBefore s hs hg).1,A y x fun s hs hg=>(hBefore s hs hg).2⟩
  intro s hs
  constructor
  · exact B.raw_roster_le_of_symbols x₀ G L hc x y s
      (fun d hd hg=>(hBefore d (hd.trans_lt hs) hg).1)
  · intro j
    obtain ⟨i,hi⟩ := B.raw_roster_le_of_symbols x₀ G L hc y x s
      (fun d hd hg=>(hBefore d (hd.trans_lt hs) hg).2) j
    have h' : VertexComparison D id s (B.place x₀ G y,j) (B.place x₀ G x,i) := hi
    exact ⟨i,(readsFullVertex L hc D s).equivalence.symm h'⟩

#print axioms AnchoredLocalAlphabet.vertex_normal
#print axioms AnchoredLocalAlphabet.first_difference_transport

end PhysicalComparison

section LiteralAnchoredPlacement
variable {a b γ : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Iio a)) (put : Rank b→Rank a) [Countable (Rank b)]
    (hi : StrictMono put) (hLower : ∀ q : Rank b,γ≤(put q).1)
    (pathRanks : Set (Rank b))
    (hPaths : ∀ q : Rank b,0<q.1 → IsSuccLimit (put q).1 → q∈pathRanks)

def scheduledPhysicalSuccessorRow (r : Rank a) (p : Before r)
    (z : RawAugmentedPlacement b) (s : ℕ) : ℕ→Bool := by
  classical
  exact if hp : p.1.1+1=r.1 then
    successorPlacementRow put (printedDiagramAddressData S).atlas r p hp hi
      (interpretedPlacement pathRanks z) s else fun _=>false

def scheduledPhysicalLimitPath (r : Rank a) (z : RawAugmentedPlacement b) (s : ℕ) : ℕ→ℕ := by
  classical
  exact if hl : IsSuccLimit r.1 then
    if hg : γ<r.1 then limitPlacementPath put pathRanks (scheduleLadder L r hl) hg
      (printedLateAgenda S hc hl hg (limitTaskNeed put hg)) z s else fun _=>0
  else fun _=>0

def printedPlacementAlphabet :
    AnchoredLocalAlphabet (printedDiagramSpec S) (printedDiagramAddressData S).atlas γ
      (RawAugmentedPlacement b) where
  rel := fun r x y=>scheduledAlphabetRel put (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) r
  seed := fun r z s=>placementSeedCode put r (interpretedPlacement pathRanks z) (liveDecode put r s)
  row := scheduledPhysicalSuccessorRow S put hi pathRanks
  path := scheduledPhysicalLimitPath (γ:=γ) S hc put pathRanks
  seedMeasured := fun r s=>
    (placementSeedCode_measurable put r _).comp (interpretedPlacement_measurable pathRanks)
  rowMeasured := fun r p s=>by
    classical
    by_cases hp : p.1.1+1=r.1
    · simp only [scheduledPhysicalSuccessorRow,dite_eq_left hp]
      exact (successorPlacementRow_measurable put (printedDiagramAddressData S).atlas r p hp hi s).comp
        (interpretedPlacement_measurable pathRanks)
    · simp only [scheduledPhysicalSuccessorRow,dite_eq_right hp]
      exact measurable_const
  pathMeasured := fun r s=>by
    classical
    by_cases hl : IsSuccLimit r.1
    · by_cases hg : γ<r.1
      · simpa only [scheduledPhysicalLimitPath,dite_eq_left hl,dite_eq_left hg] using
          limitPlacementPath_measurable put pathRanks (scheduleLadder L r hl) hg
            (printedLateAgenda S hc hl hg (limitTaskNeed put hg)) s
      · simp only [scheduledPhysicalLimitPath,dite_eq_left hl,dite_eq_right hg]
        exact measurable_const
    · simp only [scheduledPhysicalLimitPath,dite_eq_right hl]
      exact measurable_const
  default_agrees := fun r x y=>scheduledAlphabetRel_zero put _ _ r
  seed_compare := fun r h x y s t=>placementSeedCode_compare put hi hLower r h _ _ _ _
  row_compare := fun r p hp _ _ _ x y s t V hV=>by
    classical
    simpa only [scheduledPhysicalSuccessorRow,dite_eq_left hp] using
      successorPlacementRow_compare put (printedDiagramAddressData S).atlas r p hp hi
        (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) s t V hV
  path_old := by
    intro r hl ladder code e hg z s n hn
    change scheduleShape S r=.limit hl ladder code at e
    rw [scheduleShape_limit S r hl] at e
    cases e
    simpa only [scheduledPhysicalLimitPath,dite_eq_left hl,dite_eq_left hg] using
      limitPlacementPath_old put pathRanks (scheduleLadder L r hl) hg
        (printedLateAgenda S hc hl hg (limitTaskNeed put hg)) z s n hn
  path_compare := by
    intro r hl ladder code e hg x y s t
    change scheduleShape S r=.limit hl ladder code at e
    rw [scheduleShape_limit S r hl] at e
    cases e
    simpa only [scheduledPhysicalLimitPath,dite_eq_left hl,dite_eq_left hg] using
      limitPlacementPath_compare put pathRanks (scheduleLadder L r hl) hg
        (printedLateAgenda S hc hl hg (limitTaskNeed put hg)) x y s t
        (fun q h hq=>hPaths q h (hq.symm ▸ hl)) hi

include hc hi hLower hPaths in
/-- Printed Lemma 4.2.1, with the arbitrary strictly increasing
placement, literal fixed raw pre, and both inclusion directions.
At required path positions the source carries an integer header
and actual ordered path terms in earlier letter rosters. -/
theorem printed_anchored_placement
    (_hγa : γ≤a) (pre : RawPrefix (printedDiagramSpec S) γ)
    (good : goodAnchoring (printedDiagramSpec S) γ
      (completeRawPrefix (printedDiagramSpec S) pre)) :
    ∃ f : RawAugmentedPlacement b→Diagram (printedDiagramSpec S), Measurable f ∧
      (∀ x (r : Rank a) (hr : r.1<γ), f x r=pre ⟨r,hr⟩) ∧
      ∀ (x y : RawAugmentedPlacement b) (q : Rank b),
        PlacementFirstDifference (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) q →
        Prefix (printedDiagramSpec S) (put q).1 (f x) (f y) ∧
          (¬ (RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ∧
              RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q))) ∧
          (RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ↔
            PlacementRosterLe (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) q) ∧
          (RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q) ↔
            PlacementRosterLe (interpretedPlacement pathRanks y) (interpretedPlacement pathRanks x) q) := by
  let B := printedPlacementAlphabet S hc put hi hLower pathRanks hPaths
  let base := completeRawPrefix (printedDiagramSpec S) pre
  refine ⟨B.place base good,B.place_measurable base good,fun x r hr=>?_ ,?_⟩
  · simpa only [base,completeRawPrefix,dite_eq_left hr] using B.place_old base good x r hr
  · intro x y q H
    have fBefore (r : Rank a) (hr : r.1<(put q).1) (_ : γ≤r.1) :
        B.symbolsLe x y r ∧ B.symbolsLe y x r :=
      scheduledAlphabet_before_first put hi H r hr
    obtain ⟨hPre,hx,hy⟩ := B.first_difference_transport base good L hc x y (put q) (hLower q) fBefore
    obtain ⟨hX,hY⟩ := scheduledAlphabet_at_first put hi H
    have hx' := hx.trans hX
    have hy' := hy.trans hY
    exact ⟨hPre,fun h=>H.2 ⟨hx'.1 h.1,hy'.1 h.2⟩,hx',hy'⟩

theorem printed_anchored_placement_equal_rosters
    (pre : RawPrefix (printedDiagramSpec S) γ)
    (good : goodAnchoring (printedDiagramSpec S) γ
      (completeRawPrefix (printedDiagramSpec S) pre))
    (x y : RawAugmentedPlacement b)
    (h : ∀ q : Rank b,
      PlacementRosterLe (interpretedPlacement pathRanks x) (interpretedPlacement pathRanks y) q ∧
      PlacementRosterLe (interpretedPlacement pathRanks y) (interpretedPlacement pathRanks x) q) :
    let B := printedPlacementAlphabet S hc put hi hLower pathRanks hPaths
    let base := completeRawPrefix (printedDiagramSpec S) pre
    Prefix (printedDiagramSpec S) a (B.place base good x) (B.place base good y) := by
  let B := printedPlacementAlphabet S hc put hi hLower pathRanks hPaths
  let base := completeRawPrefix (printedDiagramSpec S) pre
  change Prefix (printedDiagramSpec S) a (B.place base good x) (B.place base good y)
  intro r _
  constructor
  · apply B.raw_roster_le_of_symbols base good L hc x y r
    intro s hs hg
    exact (scheduledAlphabet_oneway_iff put _ _ s).2 (fun q hq=>(h q).1)
  · intro j
    obtain ⟨i,hi'⟩ := B.raw_roster_le_of_symbols base good L hc y x r (fun s _ _=>
      (scheduledAlphabet_oneway_iff put _ _ s).2 (fun q _=>(h q).2)) j
    have hh : VertexComparison (printedDiagramSpec S) id r (B.place base good y,j) (B.place base good x,i) := hi'
    exact ⟨i,(readsFullVertex L hc (printedDiagramSpec S) r).equivalence.symm hh⟩

end LiteralAnchoredPlacement
#print axioms printed_anchored_placement
#print axioms printed_anchored_placement_equal_rosters

end
end InvariantsUniversality.Chapter4.Interval
