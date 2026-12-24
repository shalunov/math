import IUHeadlineFiberCanonizationClosedStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Equiv
open scoped Classical
noncomputable section

/-- Literal natural slots, arranged in three lanes by the remainder
modulo three. The controls do not depend on the input diagram. -/
abbrev PairOrdinarySlot := Fin 3 × ℕ

def pairOrdinarySlot : PairOrdinarySlot ≃ ℕ :=
  (Equiv.prodComm _ _).trans (Nat.divModEquiv 3).symm

abbrev PairRawRows := ℕ→ℕ→Bool

/-- At this parentless successor, old rows read old columns, the
separator for an old value reads its preceding neighborhood on the
preceding record lane, and controls own separate fixed signatures. -/
def pairOrdinaryRowOn (X Y : PairRawRows) (i j : PairOrdinarySlot) : Bool :=
  if i.1=0 then
    if j.1=0 then X i.2 j.2 else if j.1=2 then decide (j.2=0) else false
  else if i.1=1 then
    if j.1=1 then Y i.2 j.2 else if j.1=2 then decide (j.2=1) else false
  else
    if j.1=2 then decide (j.2=i.2+2) else false

def pairOrdinaryRows (X Y : PairRawRows) : PairRawRows :=
  fun i j=>pairOrdinaryRowOn X Y (pairOrdinarySlot.symm i) (pairOrdinarySlot.symm j)

@[simp] theorem pairOrdinaryRows_read (X Y : PairRawRows) (i j : PairOrdinarySlot) :
    pairOrdinaryRows X Y (pairOrdinarySlot i) (pairOrdinarySlot j)=pairOrdinaryRowOn X Y i j := by
  simp only [pairOrdinaryRows,Equiv.symm_apply_apply]

theorem pairOrdinaryRows_continuous :
    Continuous (fun p : PairRawRows×PairRawRows=>pairOrdinaryRows p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  obtain ⟨i,rfl⟩ := pairOrdinarySlot.surjective i
  obtain ⟨j,rfl⟩ := pairOrdinarySlot.surjective j
  simp only [pairOrdinaryRows_read,pairOrdinaryRowOn]
  split
  · split
    · exact ((continuous_apply j.2).comp (continuous_apply i.2 : Continuous (fun X : PairRawRows=>X i.2))).comp continuous_fst
    · exact continuous_const
  · split
    · split
      · exact ((continuous_apply j.2).comp (continuous_apply i.2 : Continuous (fun X : PairRawRows=>X i.2))).comp continuous_snd
      · exact continuous_const
    · exact continuous_const

def PairOrdinaryLaneRelation (A B : ℕ→ℕ→Prop) (i j : PairOrdinarySlot) : Prop :=
  i.1=j.1 ∧ (if i.1=0 then A i.2 j.2 else if i.1=1 then B i.2 j.2 else i.2=j.2)

def PairOrdinaryMember {ι : Type*} (R : ι→ι→Prop) (f : ι→Bool) (i : ι) : Prop :=
  ∃ j,f j=true ∧ R j i

/-- Exact tests on shared values. Within each roster the relation
is semantic equality, so duplicate raw letters mean existential
membership rather than equality of raw streams. -/
def PairOrdinaryTrace {ι : Type*} (X Y C : ι→ι→Prop) (f g : ι→Bool) : Prop :=
  ∀ i j,C i j → (PairOrdinaryMember X f i ↔ PairOrdinaryMember Y g j)

theorem pairOrdinaryMember_act_act (A B : ℕ→ℕ→Prop) (X Y : PairRawRows) (i j : ℕ) :
    PairOrdinaryMember (PairOrdinaryLaneRelation A B) (pairOrdinaryRowOn X Y (0,i)) (0,j) ↔
      PairOrdinaryMember A (X i) j := by
  constructor
  · rintro ⟨⟨c,n⟩,h,⟨rfl,hR⟩⟩
    exact ⟨n,by simpa [pairOrdinaryRowOn] using h,by simpa using hR⟩
  · rintro ⟨n,h,hR⟩
    refine ⟨(0,n),?_,rfl,?_⟩
    · simpa [pairOrdinaryRowOn] using h
    · simpa using hR

theorem pairOrdinaryMember_mark_mark (A B : ℕ→ℕ→Prop) (X Y : PairRawRows) (i j : ℕ) :
    PairOrdinaryMember (PairOrdinaryLaneRelation A B) (pairOrdinaryRowOn X Y (1,i)) (1,j) ↔
      PairOrdinaryMember B (Y i) j := by
  constructor
  · rintro ⟨⟨c,n⟩,h,⟨rfl,hR⟩⟩
    exact ⟨n,by simpa [pairOrdinaryRowOn] using h,by simpa using hR⟩
  · rintro ⟨n,h,hR⟩
    refine ⟨(1,n),?_,rfl,?_⟩
    · simpa [pairOrdinaryRowOn] using h
    · simpa using hR

def pairOrdinaryControlTag (i : PairOrdinarySlot) : ℕ :=
  if i.1=0 then 0 else if i.1=1 then 1 else i.2+2

theorem pairOrdinaryMember_control (A B : ℕ→ℕ→Prop) (X Y : PairRawRows)
    (i : PairOrdinarySlot) (j : ℕ) :
    PairOrdinaryMember (PairOrdinaryLaneRelation A B) (pairOrdinaryRowOn X Y i) (2,j) ↔
      j=pairOrdinaryControlTag i := by
  have read (n : ℕ) : pairOrdinaryRowOn X Y i (2,n)=true ↔ n=pairOrdinaryControlTag i := by
    by_cases h₀ : i.1=0
    · simp [pairOrdinaryRowOn,pairOrdinaryControlTag,h₀]
    · by_cases h₁ : i.1=1 <;> simp [pairOrdinaryRowOn,pairOrdinaryControlTag,h₀,h₁]
  constructor
  · rintro ⟨⟨_,n⟩,h,⟨rfl,hR⟩⟩
    have e : n=j := by simpa using hR
    exact e.symm.trans ((read n).mp h)
  · intro h
    refine ⟨(2,j),(read j).mpr h,rfl,?_⟩
    simp

theorem pairOrdinaryTrace_same_control_tag (A A' B B' C E : ℕ→ℕ→Prop)
    (X Y X' Y' : PairRawRows) (i j : PairOrdinarySlot)
    (h : PairOrdinaryTrace (PairOrdinaryLaneRelation A B) (PairOrdinaryLaneRelation A' B')
      (PairOrdinaryLaneRelation C E) (pairOrdinaryRowOn X Y i) (pairOrdinaryRowOn X' Y' j)) :
    pairOrdinaryControlTag i=pairOrdinaryControlTag j := by
  let n := pairOrdinaryControlTag i
  have he : PairOrdinaryLaneRelation C E (2,n) (2,n) := by
    simp [PairOrdinaryLaneRelation]
  have hh := h (2,n) (2,n) he
  rw [pairOrdinaryMember_control,pairOrdinaryMember_control] at hh
  exact hh.mp rfl

theorem pairOrdinaryMember_off_lane (A B : ℕ→ℕ→Prop) (X Y : PairRawRows) (i j : PairOrdinarySlot)
    (h : j.1≠2) (hne : i.1≠j.1) :
    ¬ PairOrdinaryMember (PairOrdinaryLaneRelation A B) (pairOrdinaryRowOn X Y i) j := by
  rintro ⟨⟨c,n⟩,hn,⟨he,_⟩⟩
  change c=j.1 at he
  subst c
  by_cases hi : i.1=0
  · have hj : j.1≠0 := fun q=>hne (hi.trans q.symm)
    simp [pairOrdinaryRowOn,hi,hj,h] at hn
  · by_cases hi' : i.1=1
    · have hj : j.1≠1 := fun q=>hne (hi'.trans q.symm)
      simp [pairOrdinaryRowOn,hi',hj,h] at hn
    · simp [pairOrdinaryRowOn,hi,hi',h] at hn

theorem pairOrdinaryTrace_act_act (A A' B B' C E : ℕ→ℕ→Prop)
    (X Y X' Y' : PairRawRows) (n m : ℕ) :
    PairOrdinaryTrace (PairOrdinaryLaneRelation A B) (PairOrdinaryLaneRelation A' B')
      (PairOrdinaryLaneRelation C E) (pairOrdinaryRowOn X Y (0,n)) (pairOrdinaryRowOn X' Y' (0,m)) ↔
      PairOrdinaryTrace A A' C (X n) (X' m) := by
  constructor
  · intro H i j hij
    have K := H (0,i) (0,j) (by simpa [PairOrdinaryLaneRelation] using hij)
    simpa only [pairOrdinaryMember_act_act] using K
  · intro H
    rintro ⟨c,i⟩ ⟨d,j⟩ ⟨e,he⟩
    change c=d at e
    subst d
    have hC : c=0 ∨ c=1 ∨ c=2 := by fin_cases c <;> decide
    rcases hC with rfl|rfl|rfl
    · rw [pairOrdinaryMember_act_act,pairOrdinaryMember_act_act]
      exact H i j (by simpa using he)
    · exact iff_of_false (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (1 : Fin 3)≠2; decide) (by change (0 : Fin 3)≠1; decide))
        (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (1 : Fin 3)≠2; decide) (by change (0 : Fin 3)≠1; decide))
    · rw [pairOrdinaryMember_control,pairOrdinaryMember_control]
      have e : i=j := by simpa using he
      subst j
      rfl

theorem pairOrdinaryTrace_mark_mark (A A' B B' C E : ℕ→ℕ→Prop)
    (X Y X' Y' : PairRawRows) (n m : ℕ) :
    PairOrdinaryTrace (PairOrdinaryLaneRelation A B) (PairOrdinaryLaneRelation A' B')
      (PairOrdinaryLaneRelation C E) (pairOrdinaryRowOn X Y (1,n)) (pairOrdinaryRowOn X' Y' (1,m)) ↔
      PairOrdinaryTrace B B' E (Y n) (Y' m) := by
  constructor
  · intro H i j hij
    have K := H (1,i) (1,j) (by simpa [PairOrdinaryLaneRelation] using hij)
    simpa only [pairOrdinaryMember_mark_mark] using K
  · intro H
    rintro ⟨c,i⟩ ⟨d,j⟩ ⟨e,he⟩
    change c=d at e
    subst d
    have hC : c=0 ∨ c=1 ∨ c=2 := by fin_cases c <;> decide
    rcases hC with rfl|rfl|rfl
    · exact iff_of_false (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (0 : Fin 3)≠2; decide) (by change (1 : Fin 3)≠0; decide))
        (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (0 : Fin 3)≠2; decide) (by change (1 : Fin 3)≠0; decide))
    · rw [pairOrdinaryMember_mark_mark,pairOrdinaryMember_mark_mark]
      exact H i j (by simpa using he)
    · rw [pairOrdinaryMember_control,pairOrdinaryMember_control]
      have e : i=j := by simpa using he
      subst j
      rfl

theorem pairOrdinaryTrace_control_control (A A' B B' C E : ℕ→ℕ→Prop)
    (X Y X' Y' : PairRawRows) (n m : ℕ) :
    PairOrdinaryTrace (PairOrdinaryLaneRelation A B) (PairOrdinaryLaneRelation A' B')
      (PairOrdinaryLaneRelation C E) (pairOrdinaryRowOn X Y (2,n)) (pairOrdinaryRowOn X' Y' (2,m)) ↔ n=m := by
  constructor
  · intro h
    have hz : n+2=m+2 := by
      simpa [pairOrdinaryControlTag] using pairOrdinaryTrace_same_control_tag _ _ _ _ _ _ _ _ _ _ _ _ h
    omega
  · rintro rfl
    rintro ⟨c,i⟩ ⟨d,j⟩ ⟨e,he⟩
    change c=d at e
    subst d
    have hC : c=0 ∨ c=1 ∨ c=2 := by fin_cases c <;> decide
    rcases hC with rfl|rfl|rfl
    · exact iff_of_false (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (0 : Fin 3)≠2; decide) (by change (2 : Fin 3)≠0; decide))
        (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (0 : Fin 3)≠2; decide) (by change (2 : Fin 3)≠0; decide))
    · exact iff_of_false (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (1 : Fin 3)≠2; decide) (by change (2 : Fin 3)≠1; decide))
        (pairOrdinaryMember_off_lane _ _ _ _ _ _ (by change (1 : Fin 3)≠2; decide) (by change (2 : Fin 3)≠1; decide))
    · rw [pairOrdinaryMember_control,pairOrdinaryMember_control]
      have e : i=j := by simpa using he
      subst j
      rfl

theorem pairOrdinaryTag_eq_implies_lane_eq (i j : PairOrdinarySlot)
    (h : pairOrdinaryControlTag i=pairOrdinaryControlTag j) : i.1=j.1 := by
  rcases i with ⟨c,i⟩
  rcases j with ⟨d,j⟩
  fin_cases c <;> fin_cases d <;> simp [pairOrdinaryControlTag] at h ⊢

theorem pairOrdinaryTrace_mixed (A A' B B' C E : ℕ→ℕ→Prop)
    (X Y X' Y' : PairRawRows) (i j : PairOrdinarySlot) (h : i.1≠j.1) :
    ¬PairOrdinaryTrace (PairOrdinaryLaneRelation A B) (PairOrdinaryLaneRelation A' B')
      (PairOrdinaryLaneRelation C E) (pairOrdinaryRowOn X Y i) (pairOrdinaryRowOn X' Y' j) :=
  fun hh=>h (pairOrdinaryTag_eq_implies_lane_eq _ _
    (pairOrdinaryTrace_same_control_tag _ _ _ _ _ _ _ _ _ _ _ _ hh))

/-- For these actual successor bit streams, absence of a shared
trace has exactly the old-row or the separator-row cause. It never
arises from the new common controls. -/
theorem pairOrdinaryPrivateTrace_iff (A A' B B' C E : ℕ→ℕ→Prop)
    (X Y X' Y' : PairRawRows) :
    (∃ i : PairOrdinarySlot,¬∃ j : PairOrdinarySlot,
      PairOrdinaryTrace (PairOrdinaryLaneRelation A B) (PairOrdinaryLaneRelation A' B')
        (PairOrdinaryLaneRelation C E) (pairOrdinaryRowOn X Y i) (pairOrdinaryRowOn X' Y' j)) ↔
      (∃ i,¬∃ j,PairOrdinaryTrace A A' C (X i) (X' j)) ∨
        ∃ i,¬∃ j,PairOrdinaryTrace B B' E (Y i) (Y' j) := by
  let R (i j : PairOrdinarySlot) :=
    PairOrdinaryTrace (PairOrdinaryLaneRelation A B) (PairOrdinaryLaneRelation A' B')
      (PairOrdinaryLaneRelation C E) (pairOrdinaryRowOn X Y i) (pairOrdinaryRowOn X' Y' j)
  have act (i j : ℕ) : R (0,i) (0,j) ↔ PairOrdinaryTrace A A' C (X i) (X' j) :=
    pairOrdinaryTrace_act_act _ _ _ _ _ _ _ _ _ _ _ _
  have mark (i j : ℕ) : R (1,i) (1,j) ↔ PairOrdinaryTrace B B' E (Y i) (Y' j) :=
    pairOrdinaryTrace_mark_mark _ _ _ _ _ _ _ _ _ _ _ _
  have ctrl (i j : ℕ) : R (2,i) (2,j) ↔ i=j :=
    pairOrdinaryTrace_control_control _ _ _ _ _ _ _ _ _ _ _ _
  have lane (i j) (h : R i j) : i.1=j.1 :=
    pairOrdinaryTag_eq_implies_lane_eq _ _ (pairOrdinaryTrace_same_control_tag _ _ _ _ _ _ _ _ _ _ _ _ h)
  change (∃ i,¬∃ j,R i j) ↔ _
  constructor
  · rintro ⟨⟨c,i⟩,h⟩
    have hc : c=0 ∨ c=1 ∨ c=2 := by fin_cases c <;> decide
    rcases hc with rfl|rfl|rfl
    · exact Or.inl ⟨i,fun ⟨j,hj⟩=>h ⟨(0,j),(act i j).mpr hj⟩⟩
    · exact Or.inr ⟨i,fun ⟨j,hj⟩=>h ⟨(1,j),(mark i j).mpr hj⟩⟩
    · exact (h ⟨(2,i),(ctrl i i).mpr rfl⟩).elim
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · refine ⟨(0,i),fun ⟨⟨c,j⟩,h⟩=>?_⟩
      have e : c=0 := (lane _ _ h).symm
      subst c
      exact hi ⟨j,(act i j).mp h⟩
    · refine ⟨(1,i),fun ⟨⟨c,j⟩,h⟩=>?_⟩
      have e : c=1 := (lane _ _ h).symm
      subst c
      exact hi ⟨j,(mark i j).mp h⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.pairOrdinaryRows_continuous
#print axioms InvariantsUniversality.Chapter4.Interval.pairOrdinaryTrace_same_control_tag

#print axioms InvariantsUniversality.Chapter4.Interval.pairOrdinaryTrace_act_act
#print axioms InvariantsUniversality.Chapter4.Interval.pairOrdinaryTrace_mark_mark
#print axioms InvariantsUniversality.Chapter4.Interval.pairOrdinaryTrace_mixed

#print axioms InvariantsUniversality.Chapter4.Interval.pairOrdinaryPrivateTrace_iff
