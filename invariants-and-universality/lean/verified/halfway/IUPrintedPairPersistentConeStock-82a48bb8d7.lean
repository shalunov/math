import IUPrintedPairFilledControlIsolationStock
import IUPrintedDiagramDependencyConeStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
local notation "D" => printedDiagramSpec S

/-- Exactly the records consulted by the old or the genuine
finite-prefix marker comparisons: all base/limit roster rows,
old/control successor rows, and the actual marker thread only. -/
def PrintedPairPersistentCone (r : Rank a) (i : ℕ) : Prop :=
  r.1=0 ∨ IsSuccLimit r.1 ∨
  (∃ j,i=printedPairAllOldSlot S r j) ∨ (∃ j,i=printedPairAllControlSlot S r j) ∨
    printedPairActualMarkerSlot S r i

private theorem pairCone_old (r : Rank a) (i : ℕ) :
    PrintedPairPersistentCone S r (printedPairAllOldSlot S r i) :=
  Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))

private theorem pairCone_control (r : Rank a) (i : ℕ) :
    PrintedPairPersistentCone S r (printedPairAllControlSlot S r i) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))

private theorem pairCone_marker (r : Rank a) (i : ℕ) (h : printedPairActualMarkerSlot S r i) :
    PrintedPairPersistentCone S r i :=
  Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem pairCone_marker_parent (r : Rank a) (k : ParentSpec r)
    (hk : (scheduleNode S r).parent=some k) (i : ℕ)
    (hm : printedPairActualMarkerSlot S r i) :
    PrintedPairPersistentCone S k.rank.1 (k.parent i) := by
  obtain ⟨o⟩ : Nonempty (Occurrence L r) := by
    obtain ⟨o,_⟩ := hm
    exact ⟨o⟩
  rcases o with ⟨t,ht,n,hn⟩
  have er : (scheduleLadder L t ht n).1=r := Subtype.ext hn
  subst r
  cases n with
  | zero =>
    rw [scheduleNode_limitZero] at hk
    contradiction
  | succ n =>
    obtain ⟨p,d,rfl⟩ := printedPairAddressChild_surj S t n i
    obtain ⟨hr,hp⟩ := printedPairAddressChild_parent S t ht n k hk p d
    rw [hr,hp]
    rcases (printedPairAddressChild_is_marker S t ht n p d).mp hm with ⟨⟨j,hj⟩,_⟩|⟨hP,_⟩
    · rw [hj,←printedPairAllOldSlot_at_rung S t ht n j]
      exact pairCone_old S _ _
    · exact pairCone_marker S _ _ hP

private theorem pairCone_constAt (x z w : Diagram D) (r : Rank a) (i : ℕ)
    (h : r.1=0 ∨ IsSuccLimit r.1) :
    printedPairAllRankPopulation S x z r i=printedPairAllRankPopulation S x w r i := by
  by_cases hO : ∃ j,printedPairAllOldSlot S r j=i
  · obtain ⟨j,rfl⟩ := hO
    rw [printedPairAllRankPopulation_old,printedPairAllRankPopulation_old]
  by_cases hC : ∃ j,printedPairAllControlSlot S r j=i
  · obtain ⟨j,rfl⟩ := hC
    rw [printedPairAllRankPopulation_control,printedPairAllRankPopulation_control]
  rw [printedPairAllRankPopulation_other _ _ _ _ _ hO hC,printedPairAllRankPopulation_other _ _ _ _ _ hO hC]
  have K (c : Shape r) (f g : c.Entry) :
      printedPairPopulationOtherEntry c i f=printedPairPopulationOtherEntry c i g := by
    cases c with
    | base => rfl
    | limit => rfl
    | successor p hp pa =>
      exfalso
      rcases h with h0|hl
      · have hn : p.1.1<0 := by simpa only [h0] using p.2
        exact (not_lt_of_ge zero_le) hn
      · exact hl.succ_ne p.1.1 ((Order.succ_eq_add_one _).trans hp)
  exact K _ _ _

theorem printedPairFilled_persistent_raw (x z w : Diagram D) (r : Rank a) (i : ℕ)
    (h : PrintedPairPersistentCone S r i) :
    printedPairFilled S x z r i=printedPairFullyMarked S x w r i := by
  rcases h with h0|hl|⟨j,rfl⟩|⟨j,rfl⟩|hm
  · exact pairCone_constAt S x _ _ r i (Or.inl h0)
  · exact pairCone_constAt S x _ _ r i (Or.inr hl)
  · unfold printedPairFilled printedPairFullyMarked
    rw [printedPairAllRankPopulation_old,printedPairAllRankPopulation_old]
  · unfold printedPairFilled printedPairFullyMarked
    rw [printedPairAllRankPopulation_control,printedPairAllRankPopulation_control]
  · have hM := printedPairActualMarkerSlot_broad S r i hm
    obtain ⟨q,hq⟩ := printedPairAfterZeroFork_only_address_successor S r i hM
    have hlt : q<r.1 := by rw [←hq]; exact lt_add_one _
    let v : Rank a := ⟨q,hlt.trans r.2⟩
    obtain ⟨pa,hV,e⟩ := shape_at_successor (show v.1+1=r.1 from hq) ((printedDiagramSpec S).shape r)
    let p : Before r := ⟨v,hV⟩
    apply (Equiv.cast (congrArg Shape.Entry e)).injective
    exact (printedPairFilled_marker_read S x z r p hq pa e i hm).trans
      (printedPairPopulation_forkSuccessor S x w r p hq pa e i hM).symm

private def pairConeParent {r : Rank a} (pa : Option (ParentSpec r)) (i : ℕ) : Prop :=
  match pa with
  | none => True
  | some k => PrintedPairPersistentCone S k.rank.1 (k.parent i)

private theorem pairCone_broad_closed_succ (x z : Diagram D) (r : Rank a) (p : Before r)
    (hs : p.1.1+1=r.1) (pa : Option (ParentSpec r))
    (e : (printedDiagramSpec S).shape r=.successor p hs pa) (i : ℕ)
    (h : PrintedPairPersistentCone S r i) :
    let f := Eq.mp (congrArg Shape.Entry e) (printedPairFullyMarked S x z r i)
    (∀ j,f j=true→PrintedPairPersistentCone S p.1 j) ∧ pairConeParent S pa i := by
  have hk : (scheduleNode S r).parent=pa := by
    have h' := (printedDiagramAddressData S).nodeParent r
    change parentSpec ((printedDiagramSpec S).shape r)=(scheduleNode S r).parent at h'
    rw [e] at h'
    exact h'.symm
  rcases h with h0|hl|⟨i,rfl⟩|⟨i,rfl⟩|hm
  · have hn : p.1.1<0 := by simpa only [h0] using p.2
    exact ((not_lt_of_ge zero_le) hn).elim
  · exact (hl.succ_ne p.1.1 ((Order.succ_eq_add_one _).trans hs)).elim
  · have H (c : Shape r) (he : c=.successor p hs pa) (v : c.Entry) :
        Eq.mp (congrArg Shape.Entry he) (printedPairPopulationOldEntry S c v)=
          printedPairPopOldNeighbors S p.1 (Eq.mp (congrArg Shape.Entry he) v) := by
      subst c
      rfl
    refine ⟨?_,?_⟩
    · dsimp only
      unfold printedPairFullyMarked
      rw [printedPairAllRankPopulation_old,H _ e]
      intro j hj
      rcases (printedPairPopOldNeighbors_support S p.1 _ _).mp hj with ⟨k,rfl,_⟩|rfl
      · exact pairCone_old S _ _
      · exact pairCone_control S _ _
    · cases pa with
      | none => trivial
      | some k =>
        change PrintedPairPersistentCone S k.rank.1 (k.parent (printedPairAllOldSlot S r i))
        rw [printedPairAllOldSlot_parent S r k hk]
        exact pairCone_old S _ _
  · refine ⟨?_,?_⟩
    · dsimp only
      unfold printedPairFullyMarked
      rw [printedPairAllRankPopulation_control_successor S x _ r p hs pa e i]
      intro j hj
      rw [of_decide_eq_true hj]
      exact pairCone_control S _ _
    · cases pa with
      | none => trivial
      | some k =>
        change PrintedPairPersistentCone S k.rank.1 (k.parent (printedPairAllControlSlot S r i))
        rw [printedPairAllControlSlot_parent S r k hk]
        exact pairCone_control S _ _
  · refine ⟨?_,?_⟩
    · dsimp only
      unfold printedPairFullyMarked
      rw [printedPairPopulation_forkSuccessor S x z r p hs pa e i (printedPairActualMarkerSlot_broad S r i hm)]
      intro j hj
      rw [of_decide_eq_true hj]
      exact pairCone_control S _ _
    · cases pa with
      | none => trivial
      | some k => exact pairCone_marker_parent S r k hk i hm

private theorem pairCone_broad_closed_lim (x z : Diagram D) (r : Rank a) (hl : IsSuccLimit r.1)
    (i : ℕ) (n : ℕ) :
    PrintedPairPersistentCone S (scheduleLadder L r hl n).1
      (prefixRead n (S.words r n)
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hl)) (printedPairFullyMarked S x z r i))) := by
  let z' := printedPairAddressForkAuxiliary S z
  obtain ⟨⟨b,j⟩,rfl⟩ := pairOrdinarySlot.surjective i
  have ho := printedPairNoOccurrence_of_limit S r hl
  have E : b=0 ∨ b=1 ∨ b=2 := by fin_cases b <;> decide
  rcases E with rfl|rfl|rfl
  · have e : pairOrdinarySlot (0,j)=printedPairAllOldSlot S r j := by
      rw [printedPairAllOldSlot,dite_eq_right ho]
    rw [e]
    change PrintedPairPersistentCone S (scheduleLadder L r hl n).1 (prefixRead n (S.words r n)
      (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hl))
        (printedPairAllRankPopulation S x z' r (printedPairAllOldSlot S r j))))
    rw [printedPairAllRankPopulation_old_limit S x z' r hl j,printedPairAllOldSlot_path]
    exact pairCone_old S _ _
  · let q := printedPairLimitMarkerWords j
    have e : pairOrdinarySlot (1,j)=printedPairLimitMarkerSlot q := by
      change pairOrdinarySlot (1,j)=pairOrdinarySlot (1,printedPairLimitMarkerWords.symm (printedPairLimitMarkerWords j))
      rw [Equiv.symm_apply_apply]
    rw [e]
    have h := printedPairAllRankPopulation_marker_limit S x z' r hl q
    change Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hl))
      (printedPairAllRankPopulation S x z' r (printedPairLimitMarkerSlot q))=
        printedPairAddressMarkerPath q at h
    change PrintedPairPersistentCone S (scheduleLadder L r hl n).1 (prefixRead n (S.words r n)
      (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hl))
        (printedPairAllRankPopulation S x z' r (printedPairLimitMarkerSlot q))))
    rw [h]
    by_cases hn : n<q.1+1
    · rw [printedPairAddressMarkerSlot_before_fork S r hl n q hn]
      exact pairCone_old S _ _
    · exact pairCone_marker S _ _ (printedPairActualMarkerSlot_on_marker_rung S r hl n q (Nat.le_of_not_gt hn))
  · have e : pairOrdinarySlot (2,j)=printedPairAllControlSlot S r j := by
      rw [printedPairAllControlSlot,dite_eq_right ho]
    rw [e]
    change PrintedPairPersistentCone S (scheduleLadder L r hl n).1 (prefixRead n (S.words r n)
      (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hl))
        (printedPairAllRankPopulation S x z' r (printedPairAllControlSlot S r j))))
    rw [printedPairAllRankPopulation_control_limit S x z' r hl j,printedPairAllControlSlot_path]
    exact pairCone_control S _ _

theorem printedPairFullyMarked_persistent_closed (x w : Diagram D) (r : Rank a) (i : ℕ)
    (h : PrintedPairPersistentCone S r i) :
    ((printedDiagramSpec S).shape r).DependenciesIn (fun p=>PrintedPairPersistentCone S p.1)
      (printedPairFullyMarked S x w r i) i := by
  let v := printedPairFullyMarked S x w r i
  rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h0|⟨q,hq⟩|hl
  · have e : (printedDiagramSpec S).shape r=.base h0 := by
      change scheduleShape S r=.base h0
      rw [scheduleShape,dite_eq_left h0]
    have H (c : Shape r) (e' : c=.base h0) (v : c.Entry) :
        c.DependenciesIn (fun p=>PrintedPairPersistentCone S p.1) v i := by
      subst c
      trivial
    exact H _ e v
  · have hq' : q+1=r.1 := by simpa only [Order.succ_eq_add_one] using hq
    have hlt : q<r.1 := by rw [←hq']; exact lt_add_one _
    let t : Rank a := ⟨q,hlt.trans r.2⟩
    obtain ⟨pa,hLt,e⟩ := shape_at_successor (show t.1+1=r.1 from hq') ((printedDiagramSpec S).shape r)
    let p : Before r := ⟨t,hLt⟩
    have H (c : Shape r) (e' : c=.successor p hq' pa) (v : c.Entry)
        (hy : (.successor p hq' pa : Shape r).DependenciesIn
          (fun p=>PrintedPairPersistentCone S p.1) (Eq.mp (congrArg Shape.Entry e') v) i) :
        c.DependenciesIn (fun p=>PrintedPairPersistentCone S p.1) v i := by
      subst c
      exact hy
    have h' := pairCone_broad_closed_succ S x w r p hq' pa e i h
    cases pa <;> exact H _ e v h'
  · have e := scheduleShape_limit S r hl
    have H (c : Shape r) (e' : c=.limit hl (scheduleLadder L r hl) (S.words r)) (v : c.Entry)
        (hy : (.limit hl (scheduleLadder L r hl) (S.words r) : Shape r).DependenciesIn
          (fun p=>PrintedPairPersistentCone S p.1) (Eq.mp (congrArg Shape.Entry e') v) i) :
        c.DependenciesIn (fun p=>PrintedPairPersistentCone S p.1) v i := by
      subst c
      exact hy
    exact H _ e v (pairCone_broad_closed_lim S x w r hl i)

theorem printedPairFilled_persistent_vertexEq (x y z w z₁ w₁ : Diagram D) (r : Rank a) (i j : ℕ)
    (hi : PrintedPairPersistentCone S r i) (hj : PrintedPairPersistentCone S r j) :
    vertexEq D (printedPairFilled S x z) (printedPairFilled S y w) r i j ↔
      vertexEq D (printedPairFullyMarked S x z₁) (printedPairFullyMarked S y w₁) r i j := by
  symm
  exact vertexEq_of_reading_dependency_cones D _ _ _ _ (PrintedPairPersistentCone S) (PrintedPairPersistentCone S)
    (fun r i h=>(printedPairFilled_persistent_raw S x z z₁ r i h).symm)
    (fun r i h=>(printedPairFilled_persistent_raw S y w w₁ r i h).symm)
    (printedPairFullyMarked_persistent_closed S x z₁) (printedPairFullyMarked_persistent_closed S y w₁)
    r i j hi hj

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairFilled_persistent_vertexEq
