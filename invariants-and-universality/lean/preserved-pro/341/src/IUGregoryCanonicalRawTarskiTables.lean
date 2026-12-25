import IUGregoryCanonicalFragmentLanguageCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open Set Function MeasureTheory
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment

/-- A raw infinitary parse bank, deliberately permitted to be ill founded.
All references use the same countable register. -/
inductive Instruction (n : ℕ)
  | equal : Fin n → Fin n → Instruction n
  | relation (k : ℕ) : ℕ → (Fin k → Fin n) → Instruction n
  | neg : ℕ → Instruction n
  | conjunction : Instruction n
  | existsOne : ℕ → Instruction n

def Instruction.tag {n : ℕ} : Instruction n →
    (Fin n × Fin n) ⊕ ((Σ k : ℕ, ℕ × (Fin k → Fin n)) ⊕ (ℕ ⊕ (Unit ⊕ ℕ)))
  | .equal i j => .inl (i,j)
  | .relation k l t => .inr (.inl ⟨k,l,t⟩)
  | .neg i => .inr (.inr (.inl i))
  | .conjunction => .inr (.inr (.inr (.inl ())))
  | .existsOne i => .inr (.inr (.inr (.inr i)))

theorem Instruction.tag_injective (n : ℕ) : Injective (@Instruction.tag n) := by
  intro i j h
  cases i <;> cases j <;> simp_all [Instruction.tag]
  obtain ⟨rfl,e⟩ := h
  cases eq_of_heq e
  exact ⟨rfl,HEq.rfl⟩

instance (n : ℕ) : Countable (Instruction n) := (Instruction.tag_injective n).countable
instance (n : ℕ) : MeasurableSpace (Instruction n) := ⊤
instance (n : ℕ) : DiscreteMeasurableSpace (Instruction n) := ⟨fun _ => trivial⟩

structure RawBank where
  inst : (n : ℕ) → ℕ → Instruction n
  conjunct : ℕ → ℕ → ℕ → ℕ

abbrev RawTruth := (n : ℕ) → ℕ → (Fin n → ℕ) → Bool

def RawBank.test (D : RawBank) (R : RelationTape ℕ) (T : RawTruth)
    (n i : ℕ) (t : Fin n → ℕ) : Instruction n → Prop
  | .equal j k => t j = t k
  | .relation k l e => R k l (t ∘ e)
  | .neg j => ¬ T n j t = true
  | .conjunction => ∀ j, T n (D.conjunct n i j) t = true
  | .existsOne j => ∃ a : ℕ, T (n+1) j (Fin.snoc t a) = true

def RawBank.validTruth (D : RawBank) (R : RelationTape ℕ) (T : RawTruth) : Prop :=
  ∀ n i t, (T n i t = true ↔ D.test R T n i t (D.inst n i))

/-- The concrete code's well-founded actual formula (if any). This relation
does not promote invalid syntax to actual formulas. -/
inductive RawBank.Codes (D : RawBank) : {n : ℕ} → ℕ → Formula n → Prop
  | equal {n i : ℕ} {j k : Fin n} : D.inst n i = .equal j k → Codes D i (.equal j k)
  | relation {n k i l : ℕ} {t : Fin k → Fin n} :
      D.inst n i = .relation k l t → Codes D i (.relation l t)
  | neg {n i j : ℕ} {p : Formula n} :
      D.inst n i = .neg j → Codes D j p → Codes D i (.neg p)
  | conjunction {n i : ℕ} {ps : ℕ → Formula n} :
      D.inst n i = .conjunction → (∀ j, Codes D (D.conjunct n i j) (ps j)) →
      Codes D i (.conjunction ps)
  | existsOne {n i j : ℕ} {p : Formula (n+1)} :
      D.inst n i = .existsOne j → Codes D j p → Codes D i (.existsOne p)

theorem RawBank.validTruth_correct {D : RawBank} (R : RelationTape ℕ) (T : RawTruth)
    (hT : D.validTruth R T) {n i : ℕ} {p : Formula n}
    (h : D.Codes i p) (t : Fin n → ℕ) :
    T n i t = true ↔ p.realize R t := by
  induction h with
  | equal e => exact (hT _ _ _).trans (by rw [e]; rfl)
  | relation e => exact (hT _ _ _).trans (by rw [e]; rfl)
  | neg e _ ih =>
    refine (hT _ _ _).trans ?_
    rw [e]
    exact not_congr (ih t)
  | conjunction e _ ih =>
    refine (hT _ _ _).trans ?_
    rw [e]
    exact forall_congr' (fun j => ih j t)
  | existsOne e _ ih =>
    refine (hT _ _ _).trans ?_
    rw [e]
    exact exists_congr (fun a => ih (Fin.snoc t a))

private theorem measurable_trace_of_countable {Z : Type u} [MeasurableSpace Z]
    {I : Type*} [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {g : Z → I} (hg : Measurable g) {P : I → Z → Prop}
    (h : ∀ i, Measurable (P i)) : Measurable (fun z => P (g z) z) := by
  have e : (fun z => P (g z) z) = fun z => ∃ i, g z = i ∧ P i z :=
    funext (fun z => propext ⟨fun hx => ⟨g z,rfl,hx⟩,by rintro ⟨_,rfl,hh⟩; exact hh⟩)
  rw [e]
  exact Measurable.exists (fun i => (hg.eq_const i).and (h i))

/-- The usual Borel checks accept all local Tarski clauses, including
countably many conjunction children, in a possibly ill-founded bank. -/
theorem RawBank.validTruth_borel {Z : Type u} [MeasurableSpace Z]
    {D : Z → RawBank} {R : Z → RelationTape ℕ} {T : Z → RawTruth}
    (hD : ∀ n i, Measurable (fun z => (D z).inst n i))
    (hC : ∀ n i j, Measurable (fun z => (D z).conjunct n i j))
    (hR : ∀ k l t, Measurable (fun z => R z k l t))
    (hT : ∀ n i t, Measurable (fun z => T z n i t = true)) :
    MeasurableSet {z | (D z).validTruth (R z) (T z)} := by
  apply Measurable.setOf
  refine Measurable.forall (fun n => Measurable.forall (fun i => Measurable.forall (fun t=>?_)))
  apply (hT n i t).iff
  refine measurable_trace_of_countable (P := fun c z => (D z).test (R z) (T z) n i t c) (hD n i) ?_
  intro c
  cases c with
  | equal a b => exact measurable_const
  | relation k l e => exact hR k l (t ∘ e)
  | neg j => exact (hT n j t).not
  | conjunction =>
    exact Measurable.forall (fun j => measurable_trace_of_countable (hC n i j)
      (fun a => hT n a t))
  | existsOne a => exact Measurable.exists (fun j => hT (n+1) a (Fin.snoc t j))

def RawTruth.agrees (M N : RawTruth) (ι : ℕ → ℕ) : Prop :=
  ∀ n i t, M n i t = N n i (ι ∘ t)

theorem RawTruth.agrees_correct {D : RawBank} (R S : RelationTape ℕ) (M N : RawTruth)
    (hM : D.validTruth R M) (hN : D.validTruth S N) {ι : ℕ → ℕ} (h : M.agrees N ι)
    {n i : ℕ} {p : Formula n} (hp : D.Codes i p) (t : Fin n → ℕ) :
    p.realize R t ↔ p.realize S (ι ∘ t) := by
  rw [← D.validTruth_correct R M hM hp t, h n i t, D.validTruth_correct S N hN hp (ι ∘ t)]

theorem RawTruth.agrees_borel {Z : Type u} [MeasurableSpace Z]
    {M N : Z → RawTruth} {ι : Z → ℕ → ℕ}
    (hM : ∀ n i t, Measurable (fun z => M z n i t))
    (hN : ∀ n i t, Measurable (fun z => N z n i t))
    (hι : ∀ i, Measurable (fun z => ι z i)) :
    MeasurableSet {z | (M z).agrees (N z) (ι z)} := by
  apply Measurable.setOf
  refine Measurable.forall (fun n => Measurable.forall (fun i => Measurable.forall (fun t=>?_)))
  refine measurable_trace_of_countable (g := fun z => ι z ∘ t)
    (P := fun w z => M z n i t = N z n i w) ?_ ?_
  · exact measurable_pi_iff.mpr (fun j => hι (t j))
  · exact fun w => (hM n i t).eq (hN n i w)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.validTruth_correct
#print axioms InvariantsUniversality.GregoryFragment.RawBank.validTruth_borel
#print axioms InvariantsUniversality.GregoryFragment.RawTruth.agrees_correct
#print axioms InvariantsUniversality.GregoryFragment.RawTruth.agrees_borel
