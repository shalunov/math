import IU13BPrefix

/-! Semantic verification of the countable reader. Membership at successors
is stated using a genuine name value and an actual R triple. At a limit
it is exactly the simultaneous test on the earlier cuts. -/
noncomputable section
namespace IU13B.Prefix
open IUActualGroundForcing IU13B.First.Ground ZFSet

variable {M : Z} {I : Type} [LinearOrder I]

def condition (a : Option ↥M) (b : ↥M → C) (v : C) : Prop :=
  match a with
  | none => True
  | some τ => ∃ p : R, p.Codes (codeEquiv.symm (b τ)) ∧ p.Test (streamEquiv.symm v)

theorem condition_iff (a : Option ↥M) (b : ↥M → C) (v : C) :
    Diagram.localTest a b v ↔ condition a b v := by
  cases a with
  | none => exact Iff.rfl
  | some τ =>
    constructor
    · rintro ⟨⟨p,hp⟩,h⟩
      exact ⟨p,hp,(hp.reads _).mp h⟩
    · rintro ⟨p,hp,h⟩
      exact ⟨⟨p,hp⟩,(hp.reads _).mpr h⟩

namespace Diagram
variable (T : Diagram M I)
abbrev Family := ∀ i, Set (T.Q i).Conditions

def Chain (w : Tuple I) (G : T.Family) : Prop :=
  (∀ i, Generic (T.Q i) (G i)) ∧
  ∀ i (p : (T.Q i).Conditions), p ∈ G i ↔
    (∀ j (h : j < i), T.cut h p ∈ G j) ∧
    ∀ j (h : Next j i), condition (T.label h p)
      (fun τ => bitsOf (val (T.Q j) (G j) τ)) (w j)

variable [WellFoundedLT I] (B : ModelsGround M) (ωM : omegaSet ∈ M)

def filters (w : Tuple I) : T.Family := fun i => T.induced i w

def test (i : I) (p : (T.Q i).Conditions) : Set (Tuple I) :=
  {w | (∀ j, Generic (T.Q j) (T.induced j w)) ∧ p ∈ T.induced i w}

def value (i : I) (τ : ↥M) : Tuple I → C := read (T.Q i) (T.induced i) τ

theorem measurable_test [Countable I] [Countable ↥M] (i : I) (p : (T.Q i).Conditions) :
    MeasurableSet (T.test i p) :=
  ((Measurable.forall fun j => generic_test (T.Q j) (T.induced j) (T.membership j)).and
    (T.membership i p)).setOf

theorem measurable_value [Countable I] [Countable ↥M] (i : I) (τ : ↥M) :
    Measurable (T.value i τ) := read_borel _ _ (T.membership i) τ

include B ωM

theorem exact_chain (w : Tuple I) (G : T.Family) :
    T.Chain w G ↔ (∀ i, Generic (T.Q i) (G i)) ∧ T.filters w = G := by
  have name (j : I) (hg : Generic (T.Q j) (T.induced j w)) :
      (fun τ : ↥M => read (T.Q j) (T.induced j) τ w) =
      (fun τ : ↥M => bitsOf (val (T.Q j) (T.induced j w) τ)) :=
    funext fun τ => read_val _ B ωM _ τ _ hg
  constructor
  · rintro ⟨generic,rule⟩
    refine ⟨generic,?_⟩
    funext i
    change T.induced i w = G i
    have wf : WellFounded (fun i j : I => i < j) := wellFounded_lt
    induction i using wf.induction with
    | h i ih =>
      ext p
      rw [T.mem_iff,rule]
      refine and_congr (forall_congr' fun j => forall_congr' fun h => ?_)
        (forall_congr' fun j => forall_congr' fun h => ?_)
      · rw [ih j h]
      · rw [name j (by rw [ih j h.1]; exact generic j),ih j h.1,condition_iff]
  · rintro ⟨generic,rfl⟩
    refine ⟨generic,fun i p => ?_⟩
    unfold filters
    rw [T.mem_iff]
    refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun h => ?_)
    rw [name j (generic j),condition_iff]

theorem test_iff (i : I) (p : (T.Q i).Conditions) (w : Tuple I) :
    w ∈ T.test i p ↔ ∃ G, T.Chain w G ∧ p ∈ G i := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨T.filters w,(T.exact_chain B ωM _ _).mpr ⟨a,rfl⟩,b⟩
  · rintro ⟨G,hg,h⟩
    obtain ⟨a,rfl⟩ := (T.exact_chain B ωM _ _).mp hg
    exact ⟨a,h⟩

theorem value_eq {w : Tuple I} {G : T.Family} (hc : T.Chain w G) (i : I) (τ : ↥M) :
    T.value i τ w = bitsOf (val (T.Q i) (G i) τ) := by
  obtain ⟨a,rfl⟩ := (T.exact_chain B ωM _ _).mp hc
  exact read_val _ B ωM _ τ _ (a i)

/-- A single test and reader for all genuine ground names on this diagram. -/
theorem reading [Countable I] [Countable ↥M] (i : I) (p : (T.Q i).Conditions) :
    ∃ (K : Set (Tuple I)) (b : ↥M → Tuple I → C), MeasurableSet K ∧
      (∀ τ, Measurable (b τ)) ∧
      (∀ w, w ∈ K ↔ ∃ G, T.Chain w G ∧ p ∈ G i) ∧
      ∀ w G, T.Chain w G → ∀ τ : ↥M, ∀ n,
        b τ w n = true ↔ digit n ∈ val (T.Q i) (G i) τ := by
  refine ⟨T.test i p,T.value i,T.measurable_test _ _,T.measurable_value i,
    T.test_iff B ωM i p,fun w G h τ n => ?_⟩
  rw [T.value_eq B ωM h]
  simp [bitsOf]

end Diagram
end IU13B.Prefix
