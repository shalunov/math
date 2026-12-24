import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace InvariantsUniversality.Chapter4.Interval
open Set Function
open scoped Classical
noncomputable section

/-- Numbers selected together with their immediate successor. -/
def printedAdjacentPositions (T : Finset ℕ) : Finset ℕ := T.filter (fun i=>i+1∈T)

/-- In [0,n), at most n-m of the m-1 gaps can break adjacency. The
injection includes a possible final endpoint n as one extra slot. -/
theorem printed_adjacent_positions_lower {n : ℕ} (T : Finset ℕ) (hT : T⊆Finset.range n) :
    2*T.card-n-1≤(printedAdjacentPositions T).card := by
  let A := printedAdjacentPositions T
  let B := T \ A
  have subA : A⊆T := Finset.filter_subset _ _
  have cardB := Finset.card_sdiff_add_card_eq_card subA
  have subT : T⊆Finset.range (n+1) := fun _ h=>
    Finset.mem_range.mpr ((Finset.mem_range.mp (hT h)).trans (Nat.lt_succ_self n))
  have jump : B.image (fun i=>i+1)⊆Finset.range (n+1) \ T := by
    intro j hj
    obtain ⟨i,bi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,ni⟩ := Finset.mem_sdiff.mp bi
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp (hT hi)))
    · intro ht
      exact ni (Finset.mem_filter.mpr ⟨hi,ht⟩)
  have len : B.card=(B.image (fun i=>i+1)).card :=
    (Finset.card_image_of_injOn (fun _ _ _ _ h=>Nat.add_right_cancel h)).symm
  have bound := Finset.card_le_card jump
  rw [←len,Finset.card_sdiff_of_subset subT,Finset.card_range] at bound
  change B.card+A.card=T.card at cardB
  change 2*T.card-n-1≤A.card
  have htn : T.card≤n := by simpa only [Finset.card_range] using Finset.card_le_card hT
  omega

def printedGappedSlot (g i : ℕ) := i+min i g

theorem printedGappedSlot_strictMono (g : ℕ) : StrictMono (printedGappedSlot g) := by
  intro i j h
  unfold printedGappedSlot
  have e : min i g≤min j g := min_le_min h.le le_rfl
  omega

theorem printedGappedSlot_succ (g i : ℕ) :
    printedGappedSlot g (i+1)=printedGappedSlot g i+1 ↔ g ≤ i := by
  unfold printedGappedSlot
  omega

/-- The exact extremal schedule: split the first min(m-1,n-m) gaps,
then put remaining selected positions consecutively. -/
theorem printed_adjacent_positions_attained (m n : ℕ) (h : m≤n) :
    ∃ T : Finset ℕ,T⊆Finset.range n ∧ T.card=m ∧
      (printedAdjacentPositions T).card=2*m-n-1 := by
  let g := min (m-1) (n-m)
  let F := printedGappedSlot g
  let T := (Finset.range m).image F
  have im : Injective F := (printedGappedSlot_strictMono g).injective
  have card : T.card=m := by
    rw [Finset.card_image_of_injOn im.injOn,Finset.card_range]
  have sub : T⊆Finset.range n := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    have ilt := Finset.mem_range.mp hi
    have hd : min i g≤n-m := (min_le_right _ _).trans (min_le_right _ _)
    exact Finset.mem_range.mpr (by change i+min i g<n; omega)
  have adj : printedAdjacentPositions T = (Finset.Ico g (m-1)).image F := by
    ext k
    constructor
    · intro hk
      obtain ⟨hk,hnext⟩ := Finset.mem_filter.mp hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hnext
      have hij : i<j := (printedGappedSlot_strictMono g).lt_iff_lt.mp (by
        change F i<F j
        rw [ej]
        exact Nat.lt_succ_self _)
      have hmin : min i g≤min j g := min_le_min hij.le le_rfl
      have hS : j=i+1 := by
        change j+min j g=i+min i g+1 at ej
        omega
      have gLE : g ≤ i := (printedGappedSlot_succ g i).mp (hS ▸ ej)
      have hiM : i<m-1 := by have hj' := Finset.mem_range.mp hj; omega
      exact Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨gLE,hiM⟩,rfl⟩
    · intro hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨gi,hiM⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,
        Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),(printedGappedSlot_succ g i).mpr gi⟩⟩
  refine ⟨T,sub,card,?_⟩
  rw [adj,Finset.card_image_of_injOn im.injOn,Nat.card_Ico]
  dsimp [g]
  omega

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_adjacent_positions_attained
