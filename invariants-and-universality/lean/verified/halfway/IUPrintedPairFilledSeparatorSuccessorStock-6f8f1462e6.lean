import IUPrintedPairPersistentRecordTransferStock
import IUPrintedPairFilledSeparatorRolesStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

private def neighborMatch (R : ℕ→ℕ→Prop) (f g : ℕ→Prop) : Prop :=
  (∀ i,f i→∃ j,g j∧R i j) ∧ (∀ j,g j→∃ i,f i∧R i j)

private theorem neighborEq_by_parts {ι : Type*} (R : ℕ→ℕ→Prop) (f g : ℕ→Bool)
    (F G : ι→ℕ→Prop) (hf : ∀ j,f j=true↔∃ i,F i j) (hg : ∀ j,g j=true↔∃ i,G i j)
    (hR : ∀ i j l m,F i l→G j m→R l m→i=j) :
    neighborEq R f g ↔ ∀ i,neighborMatch R (F i) (G i) := by
  constructor
  · intro h i
    constructor
    · intro l hl
      obtain ⟨m,hm,e⟩ := h.1 l ((hf _).mpr ⟨i,hl⟩)
      obtain ⟨j,hMj⟩ := (hg _).mp hm
      exact ⟨m,hR i j l m hl hMj e ▸ hMj,e⟩
    · intro m hm
      obtain ⟨l,hl,e⟩ := h.2 m ((hg _).mpr ⟨i,hm⟩)
      obtain ⟨j,hLj⟩ := (hf _).mp hl
      exact ⟨l,hR j i l m hLj hm e ▸ hLj,e⟩
  · intro h
    constructor
    · intro l hl
      obtain ⟨i,hi⟩ := (hf _).mp hl
      obtain ⟨m,hm,e⟩ := (h i).1 l hi
      exact ⟨m,(hg _).mpr ⟨i,hm⟩,e⟩
    · intro m hm
      obtain ⟨i,hi⟩ := (hg _).mp hm
      obtain ⟨l,hl,e⟩ := (h i).2 m hi
      exact ⟨l,(hf _).mpr ⟨i,hl⟩,e⟩

private def pairSepPart (r : Rank a) (pa : Option (ParentSpec r)) (i : ℕ)
    (p : ℕ→Bool) (b : Fin 3) (j : ℕ) : Prop :=
  if b=0 then ∃ k,j=printedPairUpperSeparatorSlot S r k ∧ p k=true
  else if b=1 then j=printedPairAllControlSlot S r 0 ∨ j=printedPairAllControlSlot S r 1
  else printedPairAddressParentRecordBit S r pa i j

private theorem pairSepPart_support (r : Rank a) (pa : Option (ParentSpec r)) (i : ℕ)
    (hPa : (scheduleNode S r).parent=pa) (p : ℕ→Bool) (j : ℕ) :
    printedPairSuccessorSeparatorSignature S r pa i p j=true ↔ ∃ b,pairSepPart S r pa i p b j := by
  by_cases he : ∃ k,printedPairUpperSeparatorEmbedding S r k=j
  · obtain ⟨k,rfl⟩ := he
    change Function.extend (printedPairUpperSeparatorEmbedding S r) p _
      (printedPairUpperSeparatorEmbedding S r k)=true ↔ _
    rw [(printedPairUpperSeparatorEmbedding S r).injective.extend_apply]
    constructor
    · intro h
      exact ⟨0,⟨k,rfl,h⟩⟩
    · rintro ⟨b,h⟩
      have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
      rcases E with rfl|rfl|rfl
      · obtain ⟨l,hl,h⟩ := h
        have eq := printedPairUpperSeparatorSlot_injective S r hl
        exact eq.symm ▸ h
      · change printedPairUpperSeparatorSlot S r k=printedPairAllControlSlot S r 0 ∨
          printedPairUpperSeparatorSlot S r k=printedPairAllControlSlot S r 1 at h
        exact (h.elim (printedPairUpperSeparatorSlot_ne_control S r k 0)
          (printedPairUpperSeparatorSlot_ne_control S r k 1)).elim
      · cases pa with
        | none => exact (show False from h).elim
        | some a =>
          change printedPairUpperSeparatorSlot S r k=printedPairAddressParentRecordSlot S r i at h
          have hFork := printedPairAddressParentRecordSlot_fork S r a hPa i
          exact (printedPairUpperSeparatorSlot_ne_fork S r k (h.symm ▸ hFork)).elim
  · unfold printedPairSuccessorSeparatorSignature
    rw [Function.extend_apply' _ _ _ he,decide_eq_true_eq]
    constructor
    · rintro (h|h|h)
      · exact ⟨1,Or.inl h⟩
      · exact ⟨1,Or.inr h⟩
      · exact ⟨2,h⟩
    · rintro ⟨b,h⟩
      have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
      rcases E with rfl|rfl|rfl
      · obtain ⟨k,hk,_⟩ := h
        exact (he ⟨k,hk.symm⟩).elim
      · exact (show j=printedPairAllControlSlot S r 0 ∨ j=printedPairAllControlSlot S r 1 from h).elim
          Or.inl (fun h=>Or.inr (Or.inl h))
      · exact Or.inr (Or.inr h)

private theorem pairSepPart_category_sep (r : Rank a) (pa : Option (ParentSpec r))
    (hPa : (scheduleNode S r).parent=pa) (i : ℕ) (p : ℕ→Bool) (b : Fin 3) (j : ℕ)
    (h : pairSepPart S r pa i p b j) :
    (∃ k,j=printedPairUpperSeparatorSlot S r k) ↔ b=0 := by
  have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  rcases E with rfl|rfl|rfl
  · exact ⟨fun _=>rfl,fun _=>by obtain ⟨k,hk,_⟩ := h; exact ⟨k,hk⟩⟩
  · refine ⟨?_,fun h=>((by decide : (1 : Fin 3)≠0) h).elim⟩
    rintro ⟨k,rfl⟩
    exact ((show printedPairUpperSeparatorSlot S r k=printedPairAllControlSlot S r 0 ∨
        printedPairUpperSeparatorSlot S r k=printedPairAllControlSlot S r 1 from h).elim
        (printedPairUpperSeparatorSlot_ne_control S r k 0)
        (printedPairUpperSeparatorSlot_ne_control S r k 1)).elim
  · refine ⟨?_,fun h=>((by decide : (2 : Fin 3)≠0) h).elim⟩
    rintro ⟨k,rfl⟩
    cases pa with
    | none => exact (show False from h).elim
    | some t =>
      have hF := printedPairAddressParentRecordSlot_fork S r t hPa i
      have he : printedPairUpperSeparatorSlot S r k=printedPairAddressParentRecordSlot S r i := h
      exact (printedPairUpperSeparatorSlot_ne_fork S r k (he.symm ▸ hF)).elim

private theorem pairSepPart_category_control (r : Rank a) (pa : Option (ParentSpec r))
    (hPa : (scheduleNode S r).parent=pa) (i : ℕ) (p : ℕ→Bool) (b : Fin 3) (j : ℕ)
    (h : pairSepPart S r pa i p b j) :
    (∃ k,j=printedPairAllControlSlot S r k) ↔ b=1 := by
  have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  rcases E with rfl|rfl|rfl
  · refine ⟨?_,fun h=>((by decide : (0 : Fin 3)≠1) h).elim⟩
    rintro ⟨k,rfl⟩
    obtain ⟨l,hl,_⟩ := h
    exact (printedPairUpperSeparatorSlot_ne_control S r l k hl.symm).elim
  · refine ⟨fun _=>rfl,fun _=>?_⟩
    exact (show j=printedPairAllControlSlot S r 0 ∨ j=printedPairAllControlSlot S r 1 from h).elim
      (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
  · refine ⟨?_,fun h=>((by decide : (2 : Fin 3)≠1) h).elim⟩
    rintro ⟨k,rfl⟩
    cases pa with
    | none => exact (show False from h).elim
    | some t =>
      have hF := printedPairAddressParentRecordSlot_fork S r t hPa i
      have he : printedPairAllControlSlot S r k=printedPairAddressParentRecordSlot S r i := h
      exact (printedPairAfterZeroFork_ne_control S r k (he.symm ▸ hF)).elim

private theorem filledControlRole_agrees (hc : Countable (Rank a)) (x y z w : Diagram D)
    (r : Rank a) (i j : ℕ)
    (h : vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j) :
    (∃ n,i=printedPairAllControlSlot S r n) ↔ (∃ n,j=printedPairAllControlSlot S r n) := by
  constructor
  · rintro ⟨n,rfl⟩
    have h' := (alphabetNameEq_actual D _ _ r j (printedPairAllControlSlot S r n)).mp
      (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D _ _ r (printedPairAllControlSlot S r n) j).mpr h))
    exact ⟨n,(printedPairFilled_control_unique S y w x z r n j).mp h'⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,(printedPairFilled_control_unique S x z y w r n i).mp h⟩

private theorem fin3_by_markers (b c : Fin 3) (h0 : b=0↔c=0) (h1 : b=1↔c=1) : b=c := by
  have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  have E' : c=0 ∨ c=1 ∨ c=2 := by fin_cases c <;> decide
  rcases E with rfl|rfl|rfl
  · exact (h0.mp rfl).symm
  · exact (h1.mp rfl).symm
  · rcases E' with rfl|rfl|rfl
    · exact ((by decide : (2 : Fin 3)≠0) (h0.mpr rfl)).elim
    · exact ((by decide : (2 : Fin 3)≠1) (h1.mpr rfl)).elim
    · rfl

/-- Exact local recursive calculation of a separator's semantic
neighbors at an ordinary (possibly addressed) successor. The
parent-record bit compares the actual earlier native parent;
both controls are genuine common letters. -/
theorem printedPairFilled_sepSignature_successor_neighborEq (hc : Countable (Rank a))
    (x y z w : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r)) (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa)
    (i j : ℕ)
    (hSep : ∀ k l,vertexEq D (printedPairFilled S x z) (printedPairFilled S y w)
      r (printedPairUpperSeparatorSlot S r k) (printedPairUpperSeparatorSlot S r l) ↔ vertexEq D x y s k l) :
    neighborEq (vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r)
      (printedPairSuccessorSeparatorSignature S r pa i (printedPairSuccessorRead S x r s hs hLt pa e i))
      (printedPairSuccessorSeparatorSignature S r pa j (printedPairSuccessorRead S y r s hs hLt pa e j)) ↔
      vertexEq D x y r i j := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let R := vertexEq D X Y r
  let Q := vertexEq D x y s
  let p := printedPairSuccessorRead S x r s hs hLt pa e i
  let q := printedPairSuccessorRead S y r s hs hLt pa e j
  let F := pairSepPart S r pa i p
  let G := pairSepPart S r pa j q
  have hPa : (scheduleNode S r).parent=pa := by
    have h' := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
    rw [e] at h'
    exact h'.symm
  have col (b c : Fin 3) (k l : ℕ) (hf : F b k) (hg : G c l) (h : R k l) : b=c :=
    fin3_by_markers b c
      ((pairSepPart_category_sep S r pa hPa i p b k hf).symm.trans
        ((printedPairFilled_separator_image_of_vertexEq S hc x y z w r s hs hLt pa e k l h).trans
          (pairSepPart_category_sep S r pa hPa j q c l hg)))
      ((pairSepPart_category_control S r pa hPa i p b k hf).symm.trans
        ((filledControlRole_agrees S hc x y z w r k l h).trans
          (pairSepPart_category_control S r pa hPa j q c l hg)))
  have hN : neighborMatch R (F 0) (G 0) ↔ neighborEq Q p q := by
    constructor
    · intro H
      constructor
      · intro k hk
        obtain ⟨j,⟨l,rfl,hl⟩,h⟩ := H.1 (printedPairUpperSeparatorSlot S r k) ⟨k,rfl,hk⟩
        exact ⟨l,hl,(hSep k l).mp h⟩
      · intro l hl
        obtain ⟨j,⟨k,rfl,hk⟩,h⟩ := H.2 (printedPairUpperSeparatorSlot S r l) ⟨l,rfl,hl⟩
        exact ⟨k,hk,(hSep k l).mp h⟩
    · intro H
      constructor
      · rintro k ⟨i',rfl,hi⟩
        obtain ⟨j',hj,h⟩ := H.1 i' hi
        exact ⟨_,⟨j',rfl,hj⟩,(hSep i' j').mpr h⟩
      · rintro l ⟨j',rfl,hj⟩
        obtain ⟨i',hi,h⟩ := H.2 j' hj
        exact ⟨_,⟨i',rfl,hi⟩,(hSep i' j').mpr h⟩
  have hC : neighborMatch R (F 1) (G 1) := by
    constructor <;> intro k h
    · change k=printedPairAllControlSlot S r 0 ∨ k=printedPairAllControlSlot S r 1 at h
      rcases h with rfl|rfl
      · exact ⟨_,Or.inl rfl,(printedPairFilled_control_unique S x z y w r 0 _).mpr rfl⟩
      · exact ⟨_,Or.inr rfl,(printedPairFilled_control_unique S x z y w r 1 _).mpr rfl⟩
    · change k=printedPairAllControlSlot S r 0 ∨ k=printedPairAllControlSlot S r 1 at h
      rcases h with rfl|rfl
      · exact ⟨_,Or.inl rfl,(printedPairFilled_control_unique S x z y w r 0 _).mpr rfl⟩
      · exact ⟨_,Or.inr rfl,(printedPairFilled_control_unique S x z y w r 1 _).mpr rfl⟩
  have hP : neighborMatch R (F 2) (G 2) ↔ parentEq (fun t=>vertexEq D x y t.1) pa i j := by
    cases pa with
    | none =>
      exact ⟨fun _=>trivial,fun _=>⟨fun _ h=>(show False from h).elim,fun _ h=>(show False from h).elim⟩⟩
    | some t =>
      have H := printedPairFilled_parentRecord_eq S x y z w r ⟨s,hLt⟩ hs t e i j
      constructor
      · intro hp
        obtain ⟨k,hk,he⟩ := hp.1 (printedPairAddressParentRecordSlot S r i) rfl
        exact H.mp ((show k=printedPairAddressParentRecordSlot S r j from hk) ▸ he)
      · intro hp
        exact ⟨fun _ h=>⟨_,rfl,(show _=printedPairAddressParentRecordSlot S r i from h).symm ▸ H.mpr hp⟩,
          fun _ h=>⟨_,rfl,(show _=printedPairAddressParentRecordSlot S r j from h).symm ▸ H.mpr hp⟩⟩
  have vShape (c : Shape r) (he : c=.successor ⟨s,hLt⟩ hs pa) (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D x y t.1) f g i j ↔
        neighborEq Q (Eq.mp (congrArg Shape.Entry he) f) (Eq.mp (congrArg Shape.Entry he) g) ∧
          parentEq (fun t=>vertexEq D x y t.1) pa i j := by
    subst c
    rfl
  rw [vertexEq_unfold,vShape _ e]
  change _ ↔ neighborEq Q p q ∧ parentEq (fun t=>vertexEq D x y t.1) pa i j
  rw [_root_.and_congr hN.symm hP.symm]
  refine (neighborEq_by_parts R _ _ F G (pairSepPart_support S r pa i hPa p)
    (pairSepPart_support S r pa j hPa q) col).trans ?_
  constructor
  · intro h
    exact ⟨h 0,h 2⟩
  · rintro ⟨h0,h2⟩ b
    have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
    rcases E with rfl|rfl|rfl
    · exact h0
    · exact hC
    · exact h2


end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_sepSignature_successor_neighborEq
