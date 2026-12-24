import IUPrintedPairFilledExactPrefixStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

theorem printedPair_value_flip (hc : Countable (Rank a)) (x y : Diagram D)
    (r : Rank a) (i j : ℕ) (h : vertexEq D x y r i j) : vertexEq D y x r j i :=
  (alphabetNameEq_actual D y x r j i).mp
    (alphabetNameEq_symm D L hc ((alphabetNameEq_actual D x y r i j).mpr h))

private theorem pairValue_trans (hc : Countable (Rank a)) (x y z : Diagram D)
    (r : Rank a) (i j k : ℕ) (h : vertexEq D x y r i j) (h' : vertexEq D y z r j k) :
    vertexEq D x z r i k :=
  (alphabetNameEq_actual D x z r i k).mp
    (alphabetNameEq_trans D L hc ((alphabetNameEq_actual D x y r i j).mpr h)
      ((alphabetNameEq_actual D y z r j k).mpr h'))

private theorem pairValue_refl (hc : Countable (Rank a)) (x : Diagram D) (r : Rank a) (i : ℕ) :
    vertexEq D x x r i i :=
  (alphabetNameEq_actual D x x r i i).mp (alphabetNameEq_refl D L hc x (.actual r i))

/-- Full positive-neighborhood comparison and shared trace agree
exactly on supported cells with counterpart values. The role
profiles of uncovered columns are immaterial. -/
theorem printedPairSharedTrace_iff_neighborEq_on_mates (hc : Countable (Rank a))
    (X Y : Diagram D) (r : Rank a) (f g : ℕ→Bool)
    (hf : ∀ i,f i=true→∃ j,vertexEq D X Y r i j)
    (hg : ∀ j,g j=true→∃ i,vertexEq D X Y r i j) :
    PairOrdinaryTrace (vertexEq D X X r) (vertexEq D Y Y r) (vertexEq D X Y r) f g ↔
      neighborEq (vertexEq D X Y r) f g := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨j,hj⟩ := hf i hi
      obtain ⟨k,hk,hkj⟩ := (h i j hj).mp ⟨i,hi,pairValue_refl S hc X r i⟩
      exact ⟨k,hk,pairValue_trans S hc X Y Y r i j k hj (printedPair_value_flip S hc Y Y r k j hkj)⟩
    · intro j hj
      obtain ⟨i,hi⟩ := hg j hj
      obtain ⟨k,hk,hki⟩ := (h i j hi).mpr ⟨j,hj,pairValue_refl S hc Y r j⟩
      exact ⟨k,hk,pairValue_trans S hc X X Y r k i j hki hi⟩
  · intro h i j hij
    constructor
    · rintro ⟨k,hk,hki⟩
      obtain ⟨l,hl,hkl⟩ := h.1 k hk
      have hkj := pairValue_trans S hc X X Y r k i j hki hij
      exact ⟨l,hl,pairValue_trans S hc Y X Y r l k j
        (printedPair_value_flip S hc X Y r k l hkl) hkj⟩
    · rintro ⟨k,hk,hkj⟩
      obtain ⟨l,hl,hlk⟩ := h.2 k hk
      have hlj := pairValue_trans S hc X Y Y r l k j hlk hkj
      exact ⟨l,hl,pairValue_trans S hc X Y X r l j i hlj
        (printedPair_value_flip S hc X Y r i j hij)⟩

theorem printedPairRawTrace_of_vertexEq (hc : Countable (Rank a))
    (x y : Diagram D) (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1)
    (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i j : ℕ)
    (h : vertexEq D x y r i j) : PrintedRawSuccessorTrace D r s hs hLt pa e x y i j := by
  have H (c : Shape r) (h : c=.successor ⟨s,hLt⟩ hs pa) (f g : c.Entry) :
      shapeEq c (fun t=>vertexEq D x y t.1) f g i j ↔
      neighborEq (vertexEq D x y s) (Eq.mp (congrArg Shape.Entry h) f) (Eq.mp (congrArg Shape.Entry h) g) ∧
      parentEq (fun t=>vertexEq D x y t.1) pa i j := by
    subst c
    rfl
  obtain ⟨hn,hp⟩ := (H _ e _ _).mp ((vertexEq_unfold D x y r i j).mp h)
  refine ⟨hp,?_⟩
  let f := printedPairSuccessorRead S x r s hs hLt pa e i
  let g := printedPairSuccessorRead S y r s hs hLt pa e j
  have hf (i : ℕ) (hi : f i=true) : ∃ j,vertexEq D x y s i j := by
    obtain ⟨j,_,hj⟩ := hn.1 i hi
    exact ⟨j,hj⟩
  have hg (j : ℕ) (hj : g j=true) : ∃ i,vertexEq D x y s i j := by
    obtain ⟨i,_,hi⟩ := hn.2 j hj
    exact ⟨i,hi⟩
  exact (printedPairSharedTrace_iff_neighborEq_on_mates S hc x y s f g hf hg).mpr hn

private theorem filledOld_neighbor_membership (hc : Countable (Rank a)) (x z : Diagram D)
    (r : Rank a) (p : ℕ→Bool) (i : ℕ) :
    PairOrdinaryMember (vertexEq D (printedPairFilled S x z) (printedPairFilled S x z) r)
      (printedPairPopOldNeighbors S r p) i ↔
    (∃ j,i=printedPairAllOldSlot S r j ∧ PairOrdinaryMember (vertexEq D x x r) p j) ∨
      i=printedPairAllControlSlot S r 0 := by
  let X := printedPairFilled S x z
  have A := printedPairAllRankPopulation_value_lanes S x x
    (printedPairFinishedAux S x z) (printedPairFinishedAux S x z) r
  constructor
  · rintro ⟨j,hj,hji⟩
    rcases (printedPairPopOldNeighbors_support S r p j).mp hj with ⟨k,rfl,hk⟩|rfl
    · obtain ⟨l,hl,hkl⟩ := printedPairFilled_old_image S hc x x z z r k i hji
      exact Or.inl ⟨l,hl,k,hk,hkl⟩
    · exact Or.inr ((printedPairFilled_control_unique S x z x z r 0 i).mp
        (printedPair_value_flip S hc X X r _ _ hji))
  · rintro (⟨j,rfl,k,hk,he⟩|rfl)
    · exact ⟨_,(printedPairPopOldNeighbors_support S r p _).mpr (Or.inl ⟨k,rfl,hk⟩),(A.old k j).mpr he⟩
    · exact ⟨_,(printedPairPopOldNeighbors_support S r p _).mpr (Or.inr rfl),(A.control 0 0).mpr rfl⟩

theorem printedPairFilled_old_neighbor_sharedTrace (hc : Countable (Rank a)) (x y z w : Diagram D)
    (r : Rank a) (p q : ℕ→Bool) :
    PairOrdinaryTrace (vertexEq D (printedPairFilled S x z) (printedPairFilled S x z) r)
      (vertexEq D (printedPairFilled S y w) (printedPairFilled S y w) r)
      (vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r)
        (printedPairPopOldNeighbors S r p) (printedPairPopOldNeighbors S r q) ↔
    PairOrdinaryTrace (vertexEq D x x r) (vertexEq D y y r) (vertexEq D x y r) p q := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let o := printedPairAllOldSlot S r
  let c := printedPairAllControlSlot S r 0
  have A := printedPairAllRankPopulation_value_lanes S x y
    (printedPairFinishedAux S x z) (printedPairFinishedAux S y w) r
  have E (j k : ℕ) : o j=o k ↔ j=k :=
    ⟨fun h=>printedPairAllOldSlot_injective S r h,congrArg o⟩
  have old (x z : Diagram D) (p : ℕ→Bool) (k : ℕ) :
      PairOrdinaryMember (vertexEq D (printedPairFilled S x z) (printedPairFilled S x z) r)
        (printedPairPopOldNeighbors S r p) (o k) ↔ PairOrdinaryMember (vertexEq D x x r) p k := by
    rw [filledOld_neighbor_membership S hc x z r p]
    constructor
    · rintro (⟨j,e,h⟩|h)
      · exact (E k j).mp e ▸ h
      · exact (printedPairAllOldSlot_ne_control S r k 0 h).elim
    · exact fun h=>Or.inl ⟨k,rfl,h⟩
  constructor
  · intro h i j he
    exact (old x z p i).symm.trans ((h _ _ ((A.old i j).mpr he)).trans (old y w q j))
  · intro h i j he
    rw [filledOld_neighbor_membership S hc x z r p,filledOld_neighbor_membership S hc y w r q]
    constructor
    · rintro (⟨k,rfl,hk⟩|rfl)
      · obtain ⟨l,rfl,hl⟩ := printedPairFilled_old_image S hc x y z w r k j he
        exact Or.inl ⟨l,rfl,(h k l hl).mp hk⟩
      · exact Or.inr ((printedPairFilled_control_unique S y w x z r 0 j).mp
          (printedPair_value_flip S hc X Y r _ _ he))
    · rintro (⟨l,rfl,hl⟩|rfl)
      · obtain ⟨k,rfl,hk⟩ := printedPairFilled_old_image S hc y x w z r l i
          (printedPair_value_flip S hc X Y r _ _ he)
        exact Or.inl ⟨k,rfl,(h k l (printedPair_value_flip S hc y x r l k hk)).mpr hl⟩
      · exact Or.inr ((printedPairFilled_control_unique S x z y w r 0 i).mp he)

theorem printedPairFilled_old_rawTrace (hc : Countable (Rank a)) (x y z w : Diagram D)
    (r s : Rank a) (hs : s.1+1=r.1) (hLt : s.1<r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor ⟨s,hLt⟩ hs pa) (i j : ℕ) :
    PrintedRawSuccessorTrace D r s hs hLt pa e (printedPairFilled S x z) (printedPairFilled S y w)
      (printedPairAllOldSlot S r i) (printedPairAllOldSlot S r j) ↔
      PrintedRawSuccessorTrace D r s hs hLt pa e x y i j := by
  let X := printedPairFilled S x z
  let Y := printedPairFilled S y w
  let f := printedPairSuccessorRead S x r s hs hLt pa e i
  let g := printedPairSuccessorRead S y r s hs hLt pa e j
  have hPa : (scheduleNode S r).parent=pa := by
    have h' := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
    rw [e] at h'
    exact h'.symm
  have hp : parentEq (fun t=>vertexEq D X Y t.1) pa
        (printedPairAllOldSlot S r i) (printedPairAllOldSlot S r j) ↔
      parentEq (fun t=>vertexEq D x y t.1) pa i j := by
    cases pa with
    | none => rfl
    | some k =>
      change vertexEq D X Y k.rank.1 (k.parent (printedPairAllOldSlot S r i))
        (k.parent (printedPairAllOldSlot S r j)) ↔ vertexEq D x y k.rank.1 (k.parent i) (k.parent j)
      rw [printedPairAllOldSlot_parent S r k hPa,printedPairAllOldSlot_parent S r k hPa]
      exact (printedPairAllRankPopulation_value_lanes S x y
        (printedPairFinishedAux S x z) (printedPairFinishedAux S y w) k.rank.1).old _ _
  unfold PrintedRawSuccessorTrace
  change (_ ∧ PairOrdinaryTrace (vertexEq D X X s) (vertexEq D Y Y s) (vertexEq D X Y s)
    (printedPairSuccessorRead S X r s hs hLt pa e (printedPairAllOldSlot S r i))
    (printedPairSuccessorRead S Y r s hs hLt pa e (printedPairAllOldSlot S r j))) ↔
    (_ ∧ PairOrdinaryTrace (vertexEq D x x s) (vertexEq D y y s) (vertexEq D x y s) f g)
  rw [printedPairFilled_oldRead S x z r s hs hLt pa e i,printedPairFilled_oldRead S y w r s hs hLt pa e j]
  exact and_congr hp (printedPairFilled_old_neighbor_sharedTrace S hc x y z w s f g)

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_old_rawTrace
