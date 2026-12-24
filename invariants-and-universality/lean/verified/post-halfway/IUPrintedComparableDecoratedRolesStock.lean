import IUPrintedComparableDecoratedRecordsStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 5100000
variable {b : Ordinal.{u}} {r : Rank b} {Z : Type v} {A : Type w}

theorem recordMatch_congr_previous
    {V W : ∀ _p : Before r,ℕ→ℕ→Prop} (h : ∀ p i j,V p i j ↔ W p i j) (P Q : PlacementRecord r) :
    PlacementRecord.Match V P Q ↔ PlacementRecord.Match W P Q :=
  ⟨fun hM=>⟨hM.1,hM.2.imp (fun _ _ H=>⟨H.1,(h _ _ _).mp H.2⟩)⟩,
    fun hM=>⟨hM.1,hM.2.imp (fun _ _ H=>⟨H.1,(h _ _ _).mpr H.2⟩)⟩⟩

theorem mutual_congr_previous
    {V W : ∀ _p : Before r,ℕ→ℕ→Prop} (h : ∀ p i j,V p i j ↔ W p i j) (P Q : DecorationRow r) :
    PlacementRecord.Mutual V P Q ↔ PlacementRecord.Mutual W P Q :=
  ⟨fun hp=>⟨fun R hR=>by
    obtain ⟨S,hS,hM⟩ := hp.1 R hR
    exact ⟨S,hS,(recordMatch_congr_previous h R S).mp hM⟩,
    fun S hS=>by
      obtain ⟨R,hR,hM⟩ := hp.2 S hS
      exact ⟨R,hR,(recordMatch_congr_previous h R S).mp hM⟩⟩,
    fun hp=>⟨fun R hR=>by
      obtain ⟨S,hS,hM⟩ := hp.1 R hR
      exact ⟨S,hS,(recordMatch_congr_previous h R S).mpr hM⟩,
      fun S hS=>by
        obtain ⟨R,hR,hM⟩ := hp.2 S hS
        exact ⟨R,hR,(recordMatch_congr_previous h R S).mpr hM⟩⟩⟩

variable (K : DecorationData b Z A)

theorem mainChunk_comparison (x y : Z) (r : Rank b) (V : ∀ _p : Before r,ℕ→ℕ→Prop)
    (h : ∀ q i j,V q (plainSlot i) (plainSlot j) ↔ placementLetterEq (K.underlying x) (K.underlying y) q.1 i j)
    (i j : ℕ) :
    PlacementRecord.Mutual V (mainChunk K x r i) (mainChunk K y r j) ↔
      placementLetterEq (K.underlying x) (K.underlying y) r i j := by
  rw [placementLetterEq_unfold,mainChunk,mainChunk,redirectChunk_mutual_iff]
  exact mutual_congr_previous h _ _

theorem headerChunk_comparison (V : ∀ _p : Before r,ℕ→ℕ→Prop) (i j : ℕ) :
    PlacementRecord.Mutual V (singletonChunk (i,[])) (singletonChunk (j,[])) ↔ i=j := by
  rw [singletonChunk_mutual_iff]
  exact and_iff_left List.Forall₂.nil

variable [Countable (Rank b)] [Countable A] [Nonempty A]

theorem decoratedPlainEq (x y : Z) (r : Rank b) : ∀ i j,
    placementLetterEq (decoratedRaw K x) (decoratedRaw K y) r (plainSlot i) (plainSlot j) ↔
    placementLetterEq (K.underlying x) (K.underlying y) r i j := by
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i j
    rw [placementLetterEq_unfold]
    simp only [decoratedRaw,decorationRole_plain,taggedChunks_mutual_iff]
    let V (q : Before r) := placementLetterEq (decoratedRaw K x) (decoratedRaw K y) q.1
    have hBase := mainChunk_comparison K x y r V (fun q=>ih q.1 q.2) i j
    refine ⟨fun h=>hBase.mp (h 1),fun h n=>?_⟩
    cases n with
    | zero => exact (headerChunk_comparison V 0 0).mpr rfl
    | succ n =>
      cases n with
      | zero => exact hBase.mpr h
      | succ n => exact emptyChunk_mutual V

omit [Countable (Rank b)] [Countable A] [Nonempty A] in
def decorationLeafEq (x y : Z) (r : Rank b) (p q : DecorationLeaf r) : Prop :=
  p.layout=q.layout ∧
    placementLetterEq (K.underlying x) (K.underlying y) (p.raw r).1 (p.raw r).2 (q.raw r).2

theorem flagChunk_comparison (x y : Z) (r : Rank b) (p q : DecorationLeaf r) (layout : p.layout=q.layout) :
    PlacementRecord.Mutual (fun v=>placementLetterEq (decoratedRaw K x) (decoratedRaw K y) v.1)
      (flagLeafChunk K x r (some p)) (flagLeafChunk K y r (some q)) ↔ decorationLeafEq K x y r p q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      rw [flagLeafChunk,flagLeafChunk,singletonChunk_mutual_iff]
      have h : p.1=q.1 := Option.some.inj layout
      change (0=0 ∧ List.Forall₂ _ [(p.1,plainSlot p.2)] [(q.1,plainSlot q.2)]) ↔
        decorationLeafEq K x y r (.inl p) (.inl q)
      rw [List.forall₂_cons]
      exact ⟨fun hm=>⟨layout,(decoratedPlainEq K x y p.1.1 _ _).mp hm.2.1.2⟩,
        fun hm=>⟨rfl,⟨h,(decoratedPlainEq K x y p.1.1 _ _).mpr hm.2⟩,List.Forall₂.nil⟩⟩
    | inr j => simp [DecorationLeaf.layout] at layout
  | inr i =>
    cases q with
    | inl q => simp [DecorationLeaf.layout] at layout
    | inr j =>
      exact (mainChunk_comparison K x y r _ (fun q=>decoratedPlainEq K x y q.1) i j).trans
        (and_iff_right rfl).symm

theorem flagChunks_comparison (x y : Z) (r : Rank b) (l m : List (DecorationLeaf r))
    (hL : l.map DecorationLeaf.layout=m.map DecorationLeaf.layout) :
    (∀ n : ℕ,PlacementRecord.Mutual (fun q=>placementLetterEq (decoratedRaw K x) (decoratedRaw K y) q.1)
      (flagLeafChunk K x r l[n]?) (flagLeafChunk K y r m[n]?)) ↔
    List.Forall₂ (decorationLeafEq K x y r) l m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact ⟨fun _=>List.Forall₂.nil,fun _ _=>emptyChunk_mutual _⟩
    | cons q m => simp at hL
  | cons p l ih =>
    cases m with
    | nil => simp at hL
    | cons q m =>
      have hp := List.cons.inj hL
      rw [List.forall₂_cons]
      refine ⟨fun h=>⟨(flagChunk_comparison K x y r p q hp.1).mp (h 0),
        (ih m hp.2).mp (fun n=>h (n+1))⟩,?_⟩
      rintro ⟨hP,hTail⟩ n
      cases n with
      | zero => exact (flagChunk_comparison K x y r p q hp.1).mpr hP
      | succ n => exact (ih m hp.2).mpr hTail n

omit [Countable (Rank b)] [Countable A] [Nonempty A] in
def decorationRoleEq (x y : Z) (r : Rank b) :
    ℕ⊕DecorationRequest A r→ℕ⊕DecorationRequest A r→Prop
  | .inl i,.inl j=>placementLetterEq (K.underlying x) (K.underlying y) r i j
  | .inr p,.inr q=>p.1=q.1 ∧
      K.sign x p.1 (p.2.map (DecorationLeaf.raw r))=K.sign y q.1 (q.2.map (DecorationLeaf.raw r)) ∧
      List.Forall₂ (decorationLeafEq K x y r) p.2 q.2
  | _,_=>False

omit [Countable (Rank b)] [Countable A] [Nonempty A] in
theorem leafEq_layout (x y : Z) (r : Rank b) {l m : List (DecorationLeaf r)}
    (h : List.Forall₂ (decorationLeafEq K x y r) l m) :
    l.map DecorationLeaf.layout=m.map DecorationLeaf.layout := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.1 ih

theorem decoratedLetterEq_roles (x y : Z) (r : Rank b) (i j : ℕ) :
    placementLetterEq (decoratedRaw K x) (decoratedRaw K y) r i j ↔
      decorationRoleEq K x y r (decorationRole r i) (decorationRole r j) := by
  rw [placementLetterEq_unfold]
  simp only [decoratedRaw,taggedChunks_mutual_iff]
  let V (q : Before r) := placementLetterEq (decoratedRaw K x) (decoratedRaw K y) q.1
  generalize hI : @decorationRole b A _ _ _ r i = I
  generalize hJ : @decorationRole b A _ _ _ r j = J
  change (∀ n,PlacementRecord.Mutual V (roleChunks K x r I n) (roleChunks K y r J n)) ↔ _
  cases I with
  | inl i =>
    cases J with
    | inl j =>
      have hBase := mainChunk_comparison K x y r V (fun q=>decoratedPlainEq K x y q.1) i j
      refine ⟨fun h=>hBase.mp (h 1),fun h n=>?_⟩
      cases n with
      | zero => exact (headerChunk_comparison V 0 0).mpr rfl
      | succ n =>
        cases n with
        | zero => exact hBase.mpr h
        | succ n => exact emptyChunk_mutual V
    | inr q =>
      simp only [decorationRoleEq,iff_false]
      intro h
      exact (flagHeader_pos _ _ _).ne ((headerChunk_comparison V _ _).mp (h 0))
  | inr p =>
    cases J with
    | inl j =>
      simp only [decorationRoleEq,iff_false]
      intro h
      exact (flagHeader_pos _ _ _).ne' ((headerChunk_comparison V _ _).mp (h 0))
    | inr q =>
      change _ ↔ p.1=q.1 ∧
        K.sign x p.1 (p.2.map (DecorationLeaf.raw r))=K.sign y q.1 (q.2.map (DecorationLeaf.raw r)) ∧
        List.Forall₂ (decorationLeafEq K x y r) p.2 q.2
      constructor
      · intro h
        obtain ⟨hA,hL,hS⟩ := (flagHeader_eq_iff _ _ _ _ _ _).mp
          ((headerChunk_comparison V _ _).mp (h 0))
        exact ⟨hA,hS,(flagChunks_comparison K x y r p.2 q.2 hL).mp (fun n=>h (n+1))⟩
      · rintro ⟨hA,hS,hF⟩ n
        have hL := leafEq_layout K x y r hF
        cases n with
        | zero => exact (headerChunk_comparison V _ _).mpr ((flagHeader_eq_iff _ _ _ _ _ _).mpr ⟨hA,hL,hS⟩)
        | succ n => exact (flagChunks_comparison K x y r p.2 q.2 hL).mpr hF n

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.decoratedLetterEq_roles
