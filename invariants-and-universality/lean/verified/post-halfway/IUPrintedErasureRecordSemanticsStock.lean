import PrintedAnchoredPlacement

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3100000

variable {b : Ordinal.{u}} {r : Rank b}

theorem lists_rel_refl {α : Type v} {E : α→α→Prop} (h : ∀ a,E a a) (l : List α) :
    List.Forall₂ E l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (h a) ih

theorem lists_rel_trans {α : Type v} {E F G : α→α→Prop}
    (h : ∀ a b c,E a b→F b c→G a c) {s t u : List α}
    (hs : List.Forall₂ E s t) (ht : List.Forall₂ F t u) : List.Forall₂ G s u := by
  induction hs generalizing u with
  | nil =>
    have H := List.forall₂_nil_left_iff.mp ht
    rw [H]
    exact List.Forall₂.nil
  | @cons a b l m hab _ ih =>
    obtain ⟨c,v,hbc,hRest,rfl⟩ := List.forall₂_cons_left_iff.mp ht
    exact List.Forall₂.cons (h a b c hab hbc) (ih hRest)

theorem referenceMatch_refl {V : ∀ _q : Before r,ℕ→ℕ→Prop}
    (h : ∀ q i,V q i i) : ∀ p,PlacementReference.Match V p p :=
  fun p=>⟨rfl,h p.1 p.2⟩

theorem referenceMatch_flip {V W : ∀ _q : Before r,ℕ→ℕ→Prop}
    (h : ∀ q i j,V q i j→W q j i) {p q : PlacementReference r}
    (hp : PlacementReference.Match V p q) : PlacementReference.Match W q p := by
  rcases p with ⟨p,i⟩
  rcases q with ⟨q,j⟩
  rcases hp with ⟨he,hx⟩
  change p=q at he
  subst q
  exact ⟨rfl,h _ _ _ hx⟩

theorem referenceMatch_trans {V W U : ∀ _q : Before r,ℕ→ℕ→Prop}
    (h : ∀ q i j k,V q i j→W q j k→U q i k) {p q t : PlacementReference r}
    (hp : PlacementReference.Match V p q) (hq : PlacementReference.Match W q t) :
    PlacementReference.Match U p t := by
  rcases p with ⟨p,i⟩
  rcases q with ⟨q,j⟩
  rcases t with ⟨t,k⟩
  rcases hp with ⟨he,hx⟩
  rcases hq with ⟨hf,hy⟩
  change p=q at he
  change q=t at hf
  subst t
  subst q
  exact ⟨rfl,h _ _ _ _ hx hy⟩

theorem recordMatch_refl {V : ∀ _q : Before r,ℕ→ℕ→Prop}
    (h : ∀ q i,V q i i) : ∀ p,PlacementRecord.Match V p p :=
  fun p=>⟨rfl,lists_rel_refl (referenceMatch_refl h) p.2⟩

theorem recordMatch_flip {V W : ∀ _q : Before r,ℕ→ℕ→Prop}
    (h : ∀ q i j,V q i j→W q j i) {p q : PlacementRecord r}
    (hp : PlacementRecord.Match V p q) : PlacementRecord.Match W q p :=
  ⟨hp.1.symm,(hp.2.imp fun _ _ hp=>referenceMatch_flip h hp).flip⟩

theorem recordMatch_trans {V W U : ∀ _q : Before r,ℕ→ℕ→Prop}
    (h : ∀ q i j k,V q i j→W q j k→U q i k) {p q t : PlacementRecord r}
    (hp : PlacementRecord.Match V p q) (hq : PlacementRecord.Match W q t) :
    PlacementRecord.Match U p t :=
  ⟨hp.1.trans hq.1,lists_rel_trans (E:=PlacementReference.Match V) (F:=PlacementReference.Match W) (G:=PlacementReference.Match U)
    (fun _ _ _ hp hq=>referenceMatch_trans h hp hq) hp.2 hq.2⟩

theorem letterEq_refl (x : RawPlacementPresentation b) (r : Rank b) (i : ℕ) :
    placementLetterEq x x r i i := by
  revert i
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i
    rw [placementLetterEq_unfold]
    exact ⟨fun P h=>⟨P,h,recordMatch_refl (fun q j=>ih q.1 q.2 j) P⟩,
      fun P h=>⟨P,h,recordMatch_refl (fun q j=>ih q.1 q.2 j) P⟩⟩

theorem letterEq_flip (x y : RawPlacementPresentation b) (r : Rank b) (i j : ℕ)
    (h : placementLetterEq x y r i j) : placementLetterEq y x r j i := by
  revert i j
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i j h
    rw [placementLetterEq_unfold] at h ⊢
    constructor
    · intro Q hQ
      obtain ⟨P,hP,h⟩ := h.2 Q hQ
      exact ⟨P,hP,recordMatch_flip (fun q i j=>ih q.1 q.2 i j) h⟩
    · intro P hP
      obtain ⟨Q,hQ,h⟩ := h.1 P hP
      exact ⟨Q,hQ,recordMatch_flip (fun q i j=>ih q.1 q.2 i j) h⟩

theorem letterEq_trans (x y z : RawPlacementPresentation b) (r : Rank b) (i j k : ℕ)
    (hxy : placementLetterEq x y r i j) (hyz : placementLetterEq y z r j k) :
    placementLetterEq x z r i k := by
  revert i j k
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i j k hxy hyz
    rw [placementLetterEq_unfold] at hxy hyz ⊢
    constructor
    · intro P hP
      obtain ⟨Q,hQ,h₁⟩ := hxy.1 P hP
      obtain ⟨U,hU,h₂⟩ := hyz.1 Q hQ
      exact ⟨U,hU,recordMatch_trans (fun q i j k=>ih q.1 q.2 i j k) h₁ h₂⟩
    · intro U hU
      obtain ⟨Q,hQ,h₂⟩ := hyz.2 U hU
      obtain ⟨P,hP,h₁⟩ := hxy.2 Q hQ
      exact ⟨P,hP,recordMatch_trans (fun q i j k=>ih q.1 q.2 i j k) h₁ h₂⟩

theorem letterEq_equivalence (r : Rank b) :
    Equivalence (fun x y : RawPlacementPresentation b×ℕ=>placementLetterEq x.1 y.1 r x.2 y.2) :=
  ⟨fun _p=>letterEq_refl _ _ _,fun h=>letterEq_flip _ _ _ _ _ h,
    fun h k=>letterEq_trans _ _ _ _ _ _ _ h k⟩

/-- Normalized membership closes up any duplicate raw arguments. It is
a property of the letter and of earlier semantic letter values. -/
def normalizedMember (x : RawPlacementPresentation b) (r : Rank b) (i : ℕ) (P : PlacementRecord r) : Prop :=
  ∃ Q : PlacementRecord r,x r i Q=true ∧
    PlacementRecord.Match (fun q=>placementLetterEq x x q.1) P Q

theorem normalizedMember_transport (x y : RawPlacementPresentation b) (r : Rank b)
    (i j : ℕ) (h : placementLetterEq x y r i j) {P Q : PlacementRecord r}
    (hP : PlacementRecord.Match (fun q=>placementLetterEq x y q.1) P Q) :
    normalizedMember x r i P ↔ normalizedMember y r j Q := by
  have hh := (placementLetterEq_unfold x y r i j).mp h
  constructor
  · rintro ⟨P',hp',hp⟩
    obtain ⟨Q',hq',hq⟩ := hh.1 P' hp'
    have H := recordMatch_trans (fun q i j k=>letterEq_trans x x y q.1 i j k) hp hq
    have G := recordMatch_flip (fun q i j=>letterEq_flip x y q.1 i j) hP
    exact ⟨Q',hq',recordMatch_trans (fun q i j k=>letterEq_trans y x y q.1 i j k) G H⟩
  · rintro ⟨Q',hq',hq⟩
    obtain ⟨P',hp',hp⟩ := hh.2 Q' hq'
    have H := recordMatch_trans (fun q i j k=>letterEq_trans x y y q.1 i j k) hP hq
    have G := recordMatch_flip (fun q i j=>letterEq_flip x y q.1 i j) hp
    exact ⟨P',hp',recordMatch_trans (fun q i j k=>letterEq_trans x y x q.1 i j k) H G⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.normalizedMember_transport
