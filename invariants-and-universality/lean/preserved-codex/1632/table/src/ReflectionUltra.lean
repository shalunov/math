import Mathlib.Order.PrimeSeparator
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Proposition 16.3.2. Ultrafilters on the Boolean algebra of truth values. -/

namespace IU1632

universe u

/-- Membership in a proper filter deciding every element and its complement. -/
structure Ultra (B : Type u) [CompleteBooleanAlgebra B] where
  holds : B → Prop
  up : ∀ {a b}, a ≤ b → holds a → holds b
  meet : ∀ {a b}, holds a → holds b → holds (a ⊓ b)
  top : holds ⊤
  bot : ¬ holds ⊥
  neg : ∀ a, holds (aᶜ) ↔ ¬ holds a

namespace Ultra

variable {B : Type u} [CompleteBooleanAlgebra B]

theorem imp (U : Ultra B) (a b : B) :
    U.holds (aᶜ ⊔ b) ↔ (U.holds a → U.holds b) := by
  constructor
  · intro hab ha
    apply U.up _ (U.meet ha hab)
    rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
    exact inf_le_right
  · intro h
    by_cases ha : U.holds a
    · exact U.up le_sup_right (h ha)
    · exact U.up le_sup_left ((U.neg a).mpr ha)

/-- Only finite meets are required for the argument on tuples. -/
theorem finite (U : Ultra B) {n : ℕ} (a : Fin n → B) (ha : ∀ i, U.holds (a i)) :
    U.holds (⨅ i, a i) := by
  have h (s : Set (Fin n)) (hs : s.Finite) : U.holds (⨅ i ∈ s, a i) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using U.top
    | @insert i s _ _ ih =>
      rw [iInf_insert]
      exact U.meet (ha i) ih
  simpa using h Set.univ Set.finite_univ

/-- Choose an ultrafilter through a nonzero condition, as in the final sentence. -/
theorem through {q : B} (hq : ⊥ < q) : ∃ U : Ultra B, U.holds q := by
  open Order in
  have hd : Disjoint (PFilter.principal q : Set B) (Ideal.principal (⊥ : B) : Set B) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hq.not_ge ((PFilter.mem_principal.mp hx).trans (Ideal.mem_principal.mp hy))
  obtain ⟨J, hJ, _, hj⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  refine ⟨{
    holds := fun x => x ∉ J
    up := fun h hx hy => hx (J.lower h hy)
    meet := fun hx hy hxy => (hJ.mem_or_mem hxy).elim hx hy
    top := hJ.toIsProper.top_notMem
    bot := fun h => h J.bot_mem
    neg := fun x => ⟨fun h hx => h (hJ.compl_mem_of_notMem hx),
      fun h hx => h (hJ.toIsProper.notMem_of_compl_mem hx)⟩
  }, Set.disjoint_left.mp hj (Order.PFilter.mem_principal.mpr le_rfl)⟩

end Ultra
end IU1632

#print axioms IU1632.Ultra.imp
#print axioms IU1632.Ultra.finite
#print axioms IU1632.Ultra.through
