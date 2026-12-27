import IU13BNames

/-! Countable prefix diagrams for §13.B.1. The genericity and name
interpretations below use the actual internal forcings of one ground.
An omitted coordinate is the top condition. No existence of a diagram
from an iteration, or generic lift out of the ground, is asserted. -/
noncomputable section
namespace IU13B.Prefix
open IUActualGroundForcing IU13B.First.Ground ZFSet
open scoped Classical
variable {M : Z} {X : Type} [MeasurableSpace X]

def bitsOf (a : Z) : C := fun n => decide (digit n ∈ a)

def read (Q : InternalForcing M) (F : X → Set Q.Conditions) (τ : Z) (w : X) : C :=
  fun n => decide (∃ p ∈ F w, AtomicForcesMem Q p (checkName Q (digit n)) τ)

theorem read_borel [Countable ↥M] (Q : InternalForcing M) (F : X → Set Q.Conditions)
    (hf : ∀ p, Measurable (fun w => p ∈ F w)) (τ : Z) : Measurable (read Q F τ) := by
  let := countable_conditions Q
  refine Measurable.of_eval fun n => measurable_to_bool ?_
  change MeasurableSet {w | read Q F τ w n = true}
  simp only [read,decide_eq_true_eq]
  exact (Measurable.exists fun p => (hf p).and measurable_const).setOf

omit [MeasurableSpace X] in
theorem read_val (Q : InternalForcing M) (B : ModelsGround M) (ωM : omegaSet ∈ M)
    (F : X → Set Q.Conditions) (τ : ↥M) (w : X) (hg : Generic Q (F w)) :
    read Q F τ w = bitsOf (val Q (F w) τ) := by
  funext n
  have eq := ground_atomic_mem Q B hg
    (checkName_mem Q (B.checkFragment Q) (Q.down ωM (mem_omegaSet n))) τ.property
  rw [val_checkName Q _ hg.nonempty] at eq
  simp only [read,bitsOf,eq]

theorem generic_test [Countable ↥M] (Q : InternalForcing M) (F : X → Set Q.Conditions)
    (hf : ∀ p, Measurable (fun w => p ∈ F w)) : Measurable (fun w => Generic Q (F w)) := by
  let := countable_conditions Q
  let Dense (D : ↥M) := D.val ⊆ Q.carrier ∧
    ∀ p : Q.Conditions, ∃ q : Q.Conditions, Q.le q p ∧ q.val ∈ D.val
  let good (w : X) :=
    (∃ p, p ∈ F w) ∧
    (∀ p q, p ∈ F w → q ∈ F w → ∃ t ∈ F w, Q.le t p ∧ Q.le t q) ∧
    (∀ p q, p ∈ F w → Q.le p q → q ∈ F w) ∧
    ∀ d : ↥M, Dense d → ∃ p ∈ F w, p.val ∈ d.val
  have m : Measurable good :=
    (Measurable.exists hf).and (Measurable.and
      (Measurable.forall fun p => Measurable.forall fun q =>
        Measurable.imp (hf p) (Measurable.imp (hf q)
          (Measurable.exists fun t => (hf t).and measurable_const)))
      (Measurable.and (Measurable.forall fun p => Measurable.forall fun q =>
        Measurable.imp (hf p) (Measurable.imp measurable_const (hf q)))
        (Measurable.forall fun _ => Measurable.imp measurable_const
          (Measurable.exists fun p => (hf p).and measurable_const))))
  apply measurableSet_setOfPred.mp
  refine m.setOf.congr (Set.ext fun w => ?_)
  constructor
  · rintro ⟨hu,hd,hup,hD⟩
    exact ⟨hu,fun p q => hd p q,fun p q => hup p q,fun {D} h s k => hD ⟨D,h⟩ ⟨s,k⟩⟩
  · intro hg
    exact ⟨hg.nonempty,fun _ _ a b => hg.directed a b,fun _ _ a b => hg.upward a b,
      fun d h => hg.meets d.property h.1 h.2⟩

def readsReal (u v : C) := u ∈ R.realDomain ∧ Reads (codeEquiv.symm u) (streamEquiv.symm v)

theorem reads_borel {a b : X → C} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun w => readsReal (a w) (b w)) :=
  measurableSet_setOfPred.mp ((ha R.realDomain_measurable).inter
    (real_Reads_measurable.preimage (ha.prodMk hb)))

variable {I : Type} [LinearOrder I]

def Next (j i : I) := j < i ∧ ∀ k < i, k ≤ j

structure Diagram (M : Z) (I : Type) [LinearOrder I] where
  Q : I → InternalForcing M
  cut : ∀ {i j : I}, j < i → (Q i).Conditions → (Q j).Conditions
  cut_cut : ∀ {i j k : I} (h : j < i) (l : k < j) (p : (Q i).Conditions),
    cut l (cut h p) = cut (l.trans h) p
  label : ∀ {i j : I}, Next j i → (Q i).Conditions → Option ↥M

namespace Diagram
variable (T : Diagram M I)

def localTest (a : Option ↥M) (b : ↥M → C) (v : C) : Prop :=
  match a with
  | none => True
  | some τ => readsReal (b τ) v

theorem local_borel (a : Option ↥M) (b : ↥M → X → C) (mb : ∀ τ, Measurable (b τ))
    (v : X → C) (mv : Measurable v) :
    Measurable (fun w => localTest a (fun τ => b τ w) (v w)) := by
  cases a with
  | none => exact measurable_const
  | some τ => exact reads_borel (mb τ) mv

abbrev Tuple (I : Type) := I → C
abbrev Reader (i : I) := Tuple I → Set (T.Q i).Conditions

def step (i : I) (F : ∀ j, j < i → T.Reader j) : T.Reader i :=
  fun w => {p | (∀ j (h : j < i), T.cut h p ∈ F j h w) ∧
    ∀ j (h : Next j i), localTest (T.label h p)
      (fun τ => read (T.Q j) (F j h.1) τ w) (w j)}

variable [WellFoundedLT I]

def induced (i : I) : T.Reader i :=
  wellFounded_lt.fix (C := T.Reader) T.step i

theorem equation (i : I) : T.induced i = T.step i (fun j _ => T.induced j) :=
  wellFounded_lt.fix_eq (C := T.Reader) T.step i

theorem mem_iff (i : I) (w : Tuple I) (p : (T.Q i).Conditions) :
    p ∈ T.induced i w ↔ (∀ j (h : j < i), T.cut h p ∈ T.induced j w) ∧
    ∀ j (h : Next j i), localTest (T.label h p)
      (fun τ => read (T.Q j) (T.induced j) τ w) (w j) := by
  rw [T.equation i]
  rfl

theorem successor {i j : I} (h : Next j i) (w : Tuple I) (p : (T.Q i).Conditions) :
    p ∈ T.induced i w ↔ T.cut h.1 p ∈ T.induced j w ∧ localTest (T.label h p)
      (fun τ => read (T.Q j) (T.induced j) τ w) (w j) := by
  rw [T.mem_iff]
  constructor
  · exact fun a => ⟨a.1 j h.1,a.2 j h⟩
  · rintro ⟨a,b⟩
    constructor
    · intro k l
      rcases (h.2 k l).eq_or_lt with rfl | m
      · exact a
      · rw [← T.cut_cut h.1 m]
        exact ((T.mem_iff _ _ _).mp a).1 k m
    · intro k l
      obtain rfl := le_antisymm (h.2 k l.1) (l.2 j h.1)
      exact b

theorem limit {i : I} (h : ∀ j, ¬ Next j i) (w : Tuple I) (p : (T.Q i).Conditions) :
    p ∈ T.induced i w ↔ ∀ j (l : j < i), T.cut l p ∈ T.induced j w := by
  rw [T.mem_iff]
  exact ⟨And.left,fun a => ⟨a,fun j k => (h j k).elim⟩⟩

theorem membership [Countable I] [Countable ↥M] (i : I) (p : (T.Q i).Conditions) :
    Measurable (fun w => p ∈ T.induced i w) := by
  have wf : WellFounded (fun i j : I => i < j) := wellFounded_lt
  induction i using wf.induction with
  | h i ih =>
    rw [T.equation i]
    refine Measurable.and (Measurable.forall fun j => Measurable.forall fun h => ih j h _)
      (Measurable.forall fun j => Measurable.forall fun h => ?_)
    exact local_borel (T.label h p) (fun τ => read (T.Q j) (T.induced j) τ)
      (fun τ => read_borel _ _ (ih j h.1) τ) _ (measurable_pi_apply j)

end Diagram
end IU13B.Prefix
