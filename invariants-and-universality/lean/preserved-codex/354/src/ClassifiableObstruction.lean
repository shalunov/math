import ClassifiableSilver
import HostJump
import ChangingHost
import Growth
import GroundCount

/-! Lines 443–446 of pins:classifiable. The first jump here is equality of
the nonempty ranges of Cantor sequences. The embedding into the original
jump is the coordinatewise lift of the classifiable Silver transversal.
The obstruction uses the public jump growth theorem and the changing-host
pinning theorem, both at their original pinning predicates. -/
namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory Cardinal
open InvariantsUniversality.GregoryFragment

abbrev cantorEq354 := Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool))
abbrev firstJump354 := hostJump cantorEq354

theorem firstJump354_borel :
    MeasurableSet {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | firstJump354.r p.1 p.2} :=
  jump_borel _ (measurableSet_eq_fun measurable_fst measurable_snd)

theorem firstJump354_unpinned : ¬ PrintedFirstJumpGroundPinned firstJump354 := by
  intro pinned
  have me : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | cantorEq354.r p.1 p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have gt : ℵ₀ < Pins.vCard.{0,0} cantorEq354 :=
    (Cardinal.cantor ℵ₀).trans_eq Pins.equality_virtual.symm
  have pin : Pins.Pinned.{0,0} firstJump354 :=
    (Pins.pinned_iff_host firstJump354 firstJump354_borel).mpr
      (printedFirstJumpGroundPinned_to_literalPoset pinned)
  have le : Pins.uCard.{0,0} firstJump354 ≤ ℵ₀ :=
    (Pins.u_min firstJump354_borel).2 ⟨le_rfl,(Pins.pinned_iff_supports _).mp pin⟩
  exact gt.not_ge ((Pins.exact_growth me gt.le).2.1.symm.le.trans le)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (cls : Scott.Classifiable F) (many : ¬ Countable (Quotient F))
include mF cls many

theorem silver_jump_reduction :
    ∃ j : (ℕ → ℕ → Bool) → (ℕ → X), Measurable j ∧
      ∀ a b, firstJump354.r a b ↔ (hostJump F).r (j a) (j b) := by
  obtain ⟨h,mh,red⟩ := classifiable_silver F mF cls many
  refine ⟨fun a i => h (a i),measurable_pi_iff.mpr fun i =>
    mh.comp (measurable_pi_apply i),fun a b => ?_⟩
  change ((∀ i, ∃ k, a i = b k) ∧ (∀ i, ∃ k, b i = a k)) ↔
    ((∀ i, ∃ k, F.r (h (a i)) (h (b k))) ∧ (∀ i, ∃ k, F.r (h (b i)) (h (a k))))
  simp only [red]

theorem uncountable_jump_unpinned : ¬ PrintedFirstJumpGroundPinned (hostJump F) := by
  intro pin
  obtain ⟨j,mj,red⟩ := silver_jump_reduction F mF cls many
  have : Nonempty (ℕ → X) := ⟨j (fun _ _ => false)⟩
  let C := HostBorelCoding.make (ℕ → X)
  apply firstJump354_unpinned
  intro D B Q _ _ _ P
  exact (pin C B Q P).pull_reduction C D P _ _ (jump_borel F mF) firstJump354_borel
    MeasurableSet.univ j mj (fun _ => mem_univ _) red

theorem uncountable_jump_not_weakly_compact :
    ¬ BorelHostArrow (hostJump F) (hostJump F) :=
  no_classifiable_host _ _ (jump_borel F mF) (jump_classifiable F cls)
    (jump_borel F mF) (uncountable_jump_unpinned F mF cls many)

#print axioms firstJump354_borel
#print axioms firstJump354_unpinned
#print axioms silver_jump_reduction
#print axioms uncountable_jump_unpinned
#check uncountable_jump_not_weakly_compact
#print axioms uncountable_jump_not_weakly_compact
end InvariantsUniversality.HomogeneousHost
