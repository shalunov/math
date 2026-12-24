import PrintedAnchoredPlacementLiteralSource

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreePlacement
open Ordinal Set Function MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

variable {b : Ordinal.{u}} {r : Rank b}

/-- One physical incidence record: its integer tag and source rank
are retained independently of the raw natural slot number. -/
def unaryToken (tag : ℕ) (p : Before r) (i : ℕ) : PlacementRecord r :=
  (tag,[(p,i)])

theorem unaryToken_match (V : ∀ _q : Before r,ℕ→ℕ→Prop)
    (tag tag' : ℕ) (p q : Before r) (i j : ℕ) :
    PlacementRecord.Match V (unaryToken tag p i) (unaryToken tag' q j) ↔
      tag=tag' ∧ p=q ∧ V p i j := by
  simp [PlacementRecord.Match,PlacementReference.Match,unaryToken,List.forall₂_cons]

def parentRecord (pa : Option (ParentSpec r)) (i : ℕ) (P : PlacementRecord r) : Prop :=
  match pa with
  | none => False
  | some p => P=unaryToken 1 p.rank (p.parent i)

def successorRecord (p : Before r) (pa : Option (ParentSpec r))
    (row : ℕ→Bool) (i : ℕ) (P : PlacementRecord r) : Prop :=
  (∃ j,row j=true ∧ P=unaryToken 0 p j) ∨ parentRecord pa i P

theorem successorRecord_measurable (p : Before r) (pa : Option (ParentSpec r))
    (i : ℕ) (P : PlacementRecord r) :
    MeasurableSet {row : ℕ→Bool | successorRecord p pa row i P} := by
  by_cases hP : parentRecord pa i P
  · simp [successorRecord,hP]
  · have h (j : ℕ) : MeasurableSet {row : ℕ→Bool | row j=true ∧ P=unaryToken 0 p j} :=
      measurableSet_readout_and_constant _ _ ((measurableSet_singleton true).preimage (measurable_pi_apply j))
    simpa only [successorRecord,hP,or_false] using measurableSet_exists_countable_readout _ h

private theorem recordMutual_iff_sets (V : ∀ _q : Before r,ℕ→ℕ→Prop)
    (P Q : PlacementRecord r→Prop) :
    PlacementRecord.Mutual V (fun u=>decide (P u)) (fun v=>decide (Q v)) ↔
      (∀ u,P u→∃ v,Q v ∧ PlacementRecord.Match V u v) ∧
      (∀ v,Q v→∃ u,P u ∧ PlacementRecord.Match V u v) := by
  simp [PlacementRecord.Mutual]

theorem successorRecords_compare (V : ∀ _q : Before r,ℕ→ℕ→Prop)
    (p : Before r) (pa : Option (ParentSpec r)) (f g : ℕ→Bool) (i j : ℕ) :
    PlacementRecord.Mutual V (fun P=>decide (successorRecord p pa f i P))
      (fun Q=>decide (successorRecord p pa g j Q)) ↔
      neighborEq (V p) f g ∧ parentEq V pa i j := by
  rw [recordMutual_iff_sets]
  have f₁ (H : ∀ u,successorRecord p pa f i u →
      ∃ v,successorRecord p pa g j v ∧ PlacementRecord.Match V u v) :
      ∀ l,f l=true → ∃ k,g k=true ∧ V p l k := by
    intro l hl
    obtain ⟨v,hv,hm⟩ := H (unaryToken 0 p l) (Or.inl ⟨l,hl,rfl⟩)
    rcases hv with ⟨k,hk,rfl⟩ | hp
    · exact ⟨k,hk,(unaryToken_match V _ _ _ _ _ _).1 hm |>.2.2⟩
    · cases pa with
      | none => contradiction
      | some q =>
        change v=unaryToken 1 q.rank (q.parent j) at hp
        subst v
        exact (Nat.zero_ne_one ((unaryToken_match V _ _ _ _ _ _).1 hm).1).elim
  have f₂ (H : ∀ v,successorRecord p pa g j v →
      ∃ u,successorRecord p pa f i u ∧ PlacementRecord.Match V u v) :
      ∀ k,g k=true → ∃ l,f l=true ∧ V p l k := by
    intro k hk
    obtain ⟨u,hu,hm⟩ := H (unaryToken 0 p k) (Or.inl ⟨k,hk,rfl⟩)
    rcases hu with ⟨l,hl,rfl⟩ | hp
    · exact ⟨l,hl,(unaryToken_match V _ _ _ _ _ _).1 hm |>.2.2⟩
    · cases pa with
      | none => contradiction
      | some q =>
        change u=unaryToken 1 q.rank (q.parent i) at hp
        subst u
        exact (Nat.one_ne_zero ((unaryToken_match V _ _ _ _ _ _).1 hm).1).elim
  constructor
  · rintro ⟨H,K⟩
    refine ⟨⟨f₁ H,f₂ K⟩,?_⟩
    cases pa with
    | none => trivial
    | some q =>
      obtain ⟨v,hv,hm⟩ := H (unaryToken 1 q.rank (q.parent i)) (Or.inr rfl)
      rcases hv with ⟨l,_,rfl⟩ | hv
      · exact (Nat.one_ne_zero ((unaryToken_match V _ _ _ _ _ _).1 hm).1).elim
      · change v=unaryToken 1 q.rank (q.parent j) at hv
        subst v
        exact ((unaryToken_match V _ _ _ _ _ _).1 hm).2.2
  · rintro ⟨⟨H,K⟩,P⟩
    constructor
    · intro u hu
      rcases hu with ⟨l,hl,rfl⟩ | hp
      · obtain ⟨k,hk,hm⟩ := H l hl
        exact ⟨unaryToken 0 p k,Or.inl ⟨k,hk,rfl⟩,(unaryToken_match V _ _ _ _ _ _).2 ⟨rfl,rfl,hm⟩⟩
      · cases pa with
        | none => contradiction
        | some q =>
          change u=unaryToken 1 q.rank (q.parent i) at hp
          subst u
          exact ⟨unaryToken 1 q.rank (q.parent j),Or.inr rfl,
            (unaryToken_match V _ _ _ _ _ _).2 ⟨rfl,rfl,P⟩⟩
    · intro v hv
      rcases hv with ⟨k,hk,rfl⟩ | hp
      · obtain ⟨l,hl,hm⟩ := K k hk
        exact ⟨unaryToken 0 p l,Or.inl ⟨l,hl,rfl⟩,(unaryToken_match V _ _ _ _ _ _).2 ⟨rfl,rfl,hm⟩⟩
      · cases pa with
        | none => contradiction
        | some q =>
          change v=unaryToken 1 q.rank (q.parent j) at hp
          subst v
          exact ⟨unaryToken 1 q.rank (q.parent i),Or.inr rfl,
            (unaryToken_match V _ _ _ _ _ _).2 ⟨rfl,rfl,P⟩⟩

end
end DegreePlacement
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreePlacement.successorRecords_compare
