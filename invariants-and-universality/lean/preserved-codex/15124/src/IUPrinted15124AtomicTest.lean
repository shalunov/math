import IU15124Canonical

/-! Invariants and Universality, Corollary 15.12.4, uni:mb:ipt.
Both elementary host numbers come from §15.12.1. No comparison
of b with one is involved in the branch test. -/
open FirstOrder
open scoped Cardinal
namespace InvariantsUniversality.ResidualDetector.AtomicTest
universe u v
noncomputable section

variable {σ : Signature.{v}} [Finite σ.Op] {A B₀ : Type u}
  [AlgebraOf σ A] [Finite A] [Nontrivial A]
  [BooleanAlgebra B₀] [Nontrivial B₀] [Countable B₀]

theorem printed_corollary_15_12_4
    (hB₀ : ∀ b : B₀, ¬ IsAtom b)
    (E : Set (Equation σ)) (hA : ModelsEquations E A) (hE : EquationsCongruenceModular E A)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hle : «λ» ≤ κ) :
    (∀ T : σ.actualFirstOrderLanguage.Theory,
      (T = actualNativeNonemptyCompanionTheory σ A ∨ T = actualAtomlessPowerTheory σ B₀ A) →
      T.IsComplete ∧
      (Abelian σ A ↔ Stable.{u,v} T) ∧
      (Stable.{u,v} T ↔ NIP.{u,v} T) ∧
      (Abelian σ A ↔ NIP.{u,v} T) ∧
      (¬ Abelian σ A ↔ IP.{u,v} T) ∧
      (Stable.{u,v} T → IsLeast (ActualElementaryModelHostCosts T «λ» κ) 1) ∧
      (IP.{u,v} T → IsLeast (ActualElementaryModelHostCosts T «λ» κ)
        (sInf (BooleanHostCosts «λ» κ)))) ∧
    (¬ Abelian σ A →
      ∃ (m r : ℕ) (t : Term σ (Fin m ⊕ Fin r)) (a b : Fin m → A) (c d : Fin r → A),
        t.eval (Sum.elim a c) = t.eval (Sum.elim a d) ∧
        t.eval (Sum.elim b c) ≠ t.eval (Sum.elim b d) ∧
        (equation t).IsAtomic ∧
        (∀ n, ArrayAt (equation t) (row (n:=n) a b) (column c d)) ∧
        FormulaIP.{u,v} (actualNativeNonemptyCompanionTheory σ A) (equation t) ∧
        FormulaIP.{u,v} (actualAtomlessPowerTheory σ B₀ A) (equation t)) ∧
    IsLeast (BooleanHostCosts «λ» κ) (sInf (BooleanHostCosts «λ» κ)) := by
  refine ⟨?_,common_atomic_ip hB₀,booleanHostCosts_minimum_attained «λ» κ hle⟩
  intro T ht
  have hcan : Canonical σ A B₀ T := ht
  obtain ⟨hs,hn,ha,hi⟩ := branch_equivalences hA hE hB₀ hcan
  have hcost : IsLeast (ActualElementaryModelHostCosts T «λ» κ)
      (printedOrdinaryHostNumber15121 (σ:=σ) A «λ» κ) := by
    rcases ht with rfl | rfl
    · exact printed_native_companion_elementary_minimum_15_12_1 E hA hE «λ» κ hlam hle
    · exact printed_atomless_theory_host_minimum_15_12_1 hB₀ Cardinal.mk_le_aleph0
        E hA hE «λ» κ hlam hle
  refine ⟨canonical_complete hcan,hs,hn,ha,hi,?_,?_⟩
  all_goals unfold Abelian at hs hi
  · intro h
    rw [printedOrdinaryHostNumber15121,ite_eq_left (hs.mpr h)] at hcost
    exact hcost
  · intro h
    rw [printedOrdinaryHostNumber15121,ite_eq_right (hi.mpr h)] at hcost
    exact hcost

#check printed_corollary_15_12_4
#print axioms printed_corollary_15_12_4
end
end InvariantsUniversality.ResidualDetector.AtomicTest
