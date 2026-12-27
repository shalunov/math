import IU322Conditional
import CECanonical321
import IU311Whole

/-! Corollary 3.2.2 in an arbitrary membership model of ZF + AD. -/
open IU16410 IU823FO Function
set_option autoImplicit false
namespace IU322.Internal
universe u

/-- The two forms of the mixed theorem and the full unary source
live over the same membership model and the same determinacy hypothesis. -/
theorem contracts_on_model (M : Model.{u}) (ad : AD M) :
    CE321.Conclusion M ∧ CE321.OrdinalProjection M ∧ IU311Internal.Printed311AD M :=
  ⟨CE321.eqcanon_internal M ad, CE321.ordinal_projection_311 M ad,
    IU311Internal.printed_canonical_3_1_1 M ad⟩

/-- Every internal graph on literal unordered pairs. The mixed receiver
uses the ordinal projection to get a single copy for classification and
all fifteen realizations. The list component applies to every thinning. -/
theorem printed_fifteen_rules_3_2_2_AD (M : Model.{u}) (ad : AD M) :
    ∀ g : M.obj, On M g (pairs M (space M)) (read M g) →
    Nat.card Rule = 15 ∧ Injective (ruleCode M) ∧
    (∃ T, ∀ z, M.mem z T ↔ ∃ r : Rule, ∃ f,
      z = M.ordered (ruleCode M r) f ∧ On M f (pairs M (space M)) (actual M r)) ∧
    (∃ e, CE321.Copy M e ∧ injection M e (hat M) (space M) ∧
      (∃ G, On M G (pairs M (hat M)) (read M g ∘ onPair M e)) ∧
      (∃ Q, ∀ p q, M.mem (M.ordered p q) Q ↔ M.mem p (pairs M (hat M)) ∧
        M.mem q (pairs M (hat M)) ∧ read M g (onPair M e p) = read M g (onPair M e q)) ∧
      (∃! r : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
        (read M g (onPair M e p) = read M g (onPair M e q) ↔ actual M r p = actual M r q)) ∧
      (∀ r, ∃ f, On M f (pairs M (space M)) (actual M r) ∧
        ∃! s : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
          (read M f (onPair M e p) = read M f (onPair M e q) ↔ actual M s p = actual M s q)) ∧
      ∀ r p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
        (actual M r (onPair M e p) = actual M r (onPair M e q) ↔ actual M r p = actual M r q)) ∧
    (∀ r s, (∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r p = actual M r q ↔ actual M s p = actual M s q)) → r = s) ∧
    ∀ A B t, M.sub (space M) A → M.sub B (hat M) → injection M t A B → ∀ r s,
      ((∀ p q, M.mem p (pairs M A) → M.mem q (pairs M A) →
        (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
         actual M s (onPair M t p) = actual M s (onPair M t q))) → r = s) ∧
      ((∀ p q, M.mem p (pairs M A) → M.mem q (pairs M A) →
        (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
         actual M s p = actual M s q)) → r = s) := by
  have sources := (contracts_on_model M ad).2
  exact fifteen_of_internal_inputs M sources.1 sources.2

end IU322.Internal
