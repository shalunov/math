import IUPrintedPairCanonicalTypeBorelStock

namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory
open scoped Classical
noncomputable section

abbrev TraceReal := ℕ→Bool
abbrev TraceTape := ℕ→TraceReal

def traceOldTag (n : ℕ) := cantorTag (n+1) (fun _ : ℕ=>false)
def traceNewTag (v : TraceReal) := cantorTag 0 v

theorem traceOldTag_injective : Injective traceOldTag := by
  intro n m h
  exact Nat.succ.inj ((cantorTags.compare _ _ _ _).mp h).1

theorem traceNewTag_injective : Injective traceNewTag := by
  intro v w h
  exact ((cantorTags.compare _ _ _ _).mp h).2

theorem traceOldTag_ne_new (n : ℕ) (v : TraceReal) : traceOldTag n≠traceNewTag v := by
  intro h
  have e := ((cantorTags.compare _ _ _ _).mp h).1
  exact Nat.succ_ne_zero n e

def traceTaggedRoster (x : TraceTape) : TraceTape :=
  fun n=>(Equiv.natSumNatEquivNat.symm n).elim traceOldTag (traceNewTag ∘ x)

def traceTaggedRow (x : TraceTape) (p : ℕ) (w : ℕ→Bool) : TraceTape
  | 0 => traceOldTag 0
  | 1 => traceOldTag (p+1)
  | n+2 => if w n then traceNewTag (x n) else traceOldTag 0

def traceNeighborSet (x : TraceTape) (w : ℕ→Bool) := {v | ∃ i,w i=true ∧ x i=v}

def traceEncodedRow (p : ℕ) (V : Set TraceReal) : Set TraceReal :=
  {traceOldTag 0,traceOldTag (p+1)} ∪ traceNewTag '' V

theorem traceTaggedRoster_range (x : TraceTape) :
    range (traceTaggedRoster x) = range traceOldTag ∪ traceNewTag '' range x := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    unfold traceTaggedRoster
    cases e : Equiv.natSumNatEquivNat.symm i with
    | inl j => exact Or.inl ⟨j,by simp only [Sum.elim_inl]⟩
    | inr j => exact Or.inr ⟨x j,mem_range_self j,by simp only [Sum.elim_inr,comp_apply]⟩
  · rintro (⟨j,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
    · exact ⟨Equiv.natSumNatEquivNat (.inl j),by simp [traceTaggedRoster]⟩
    · exact ⟨Equiv.natSumNatEquivNat (.inr j),by simp [traceTaggedRoster]⟩

theorem traceTaggedRow_range (x : TraceTape) (p : ℕ) (w : ℕ→Bool) :
    range (traceTaggedRow x p w)=traceEncodedRow p (traceNeighborSet x w) := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact Or.inl (mem_insert _ _)
    | succ i =>
      cases i with
      | zero => exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
      | succ n =>
        by_cases h : w n=true
        · exact Or.inr ⟨x n,⟨n,h,rfl⟩,by simp only [traceTaggedRow,h,ite_true]⟩
        · left
          have hi : traceTaggedRow x p w (n+2)=traceOldTag 0 := by simp [traceTaggedRow,h]
          exact hi.symm ▸ mem_insert _ _
  · rintro (h|⟨_,⟨i,hi,rfl⟩,rfl⟩)
    · rcases mem_insert_iff.mp h with h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(mem_singleton_iff.mp h).symm⟩
    · exact ⟨i+2,by simp only [traceTaggedRow,hi,ite_true]⟩

private theorem traceNewTag_not_base {p : ℕ} {v : TraceReal} :
    traceNewTag v∉({traceOldTag 0,traceOldTag (p+1)} : Set TraceReal) := by
  intro h
  rcases mem_insert_iff.mp h with h|h
  · exact traceOldTag_ne_new _ _ h.symm
  · exact traceOldTag_ne_new _ _ (mem_singleton_iff.mp h).symm

theorem traceEncodedRow_equal_iff (p q : ℕ) (V W : Set TraceReal) :
    traceEncodedRow p V=traceEncodedRow q W ↔ p=q ∧ V=W := by
  constructor
  · intro h
    have mark : traceOldTag (p+1)∈traceEncodedRow q W := h ▸ Or.inl (mem_insert_of_mem _ (mem_singleton _))
    have pq : p=q := by
      rcases mark with z|⟨v,_,hv⟩
      · rcases mem_insert_iff.mp z with e|e
        · exact (Nat.succ_ne_zero _ (traceOldTag_injective e)).elim
        · exact Nat.succ.inj (traceOldTag_injective (mem_singleton_iff.mp e))
      · exact (traceOldTag_ne_new _ _ hv.symm).elim
    have read (p : ℕ) (S : Set TraceReal) (v : TraceReal) :
        traceNewTag v∈traceEncodedRow p S ↔ v∈S := by
      constructor
      · rintro (z|⟨t,ht,e⟩)
        · exact (traceNewTag_not_base z).elim
        · exact traceNewTag_injective e ▸ ht
      · intro hv
        exact Or.inr ⟨v,hv,rfl⟩
    exact ⟨pq,Set.ext fun v=>(read p V v).symm.trans (Iff.of_eq (congrArg (fun S=>traceNewTag v∈S) h)
      |>.trans (read q W v))⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem traceTaggedRoster_subset_iff (x y : TraceTape) :
    range (traceTaggedRoster x)⊆range (traceTaggedRoster y) ↔ range x⊆range y := by
  rw [traceTaggedRoster_range,traceTaggedRoster_range]
  constructor
  · intro h t ht
    have e := h (Or.inr ⟨t,ht,rfl⟩)
    rcases e with ⟨n,hn⟩|⟨v,hv,hv'⟩
    · exact (traceOldTag_ne_new _ _ hn).elim
    · exact traceNewTag_injective hv' ▸ hv
  · intro h
    exact union_subset_union_right _ (image_mono h)

theorem traceEncodedRow_inter_roster (p : ℕ) (V : Set TraceReal) (x : TraceTape) :
    traceEncodedRow p V ∩ range (traceTaggedRoster x) = traceEncodedRow p (V∩range x) := by
  rw [traceTaggedRoster_range]
  ext t
  constructor
  · rintro ⟨r,c⟩
    rcases r with e|⟨v,hv,rfl⟩
    · exact Or.inl e
    · rcases c with ⟨n,hn⟩|⟨z,hz,e⟩
      · exact (traceOldTag_ne_new _ _ hn).elim
      · exact Or.inr ⟨v,⟨hv,traceNewTag_injective e ▸ hz⟩,rfl⟩
  · rintro (h|⟨v,⟨hv,hx⟩,rfl⟩)
    · refine ⟨Or.inl h,Or.inl ?_⟩
      rcases mem_insert_iff.mp h with h|h
      · exact ⟨0,h.symm⟩
      · exact ⟨p+1,(mem_singleton_iff.mp h).symm⟩
    · exact ⟨Or.inr ⟨v,hv,rfl⟩,Or.inr ⟨v,hx,rfl⟩⟩

theorem traceTaggedRow_subset (x : TraceTape) (p : ℕ) (w : ℕ→Bool) :
    range (traceTaggedRow x p w)⊆range (traceTaggedRoster x) := by
  rw [traceTaggedRow_range,←inter_eq_left,traceEncodedRow_inter_roster]
  have h : traceNeighborSet x w⊆range x := by rintro _ ⟨i,_,hi⟩; exact ⟨i,hi⟩
  rw [inter_eq_left.mpr h]

theorem traceTaggedRow_equal_iff (x y : TraceTape) (p q : ℕ) (w z : ℕ→Bool) :
    range (traceTaggedRow x p w)=range (traceTaggedRow y q z) ↔
      p=q ∧ traceNeighborSet x w=traceNeighborSet y z := by
  rw [traceTaggedRow_range,traceTaggedRow_range,traceEncodedRow_equal_iff]

theorem traceTaggedRow_trace_iff (x y : TraceTape) (p q : ℕ) (w z : ℕ→Bool) :
    range (traceTaggedRow x p w)=range (traceTaggedRow y q z)∩range (traceTaggedRoster x) ↔
      p=q ∧ traceNeighborSet x w=traceNeighborSet y z∩range x := by
  rw [traceTaggedRow_range,traceTaggedRow_range,traceEncodedRow_inter_roster,traceEncodedRow_equal_iff]

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.traceTaggedRow_trace_iff
