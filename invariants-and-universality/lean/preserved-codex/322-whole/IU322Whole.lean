import IU322InternalAD

/-! Corollary 3.2.2, Fifteen rules for unordered pairs.
Canonical-Equivalences.tex, lines 14–28 and 259–285.
The codomain and the carrier of the membership model are independent. -/
open IU16410 IU823FO Function
open IU321 (X Xh MixedBorel BorelLift PreservesShapes ENum denote)
open scoped IU321
set_option autoImplicit false
namespace IU322
open Internal
universe u v

/-- The two printed readings. Both quantify over the original domains
and give uniqueness, all fifteen realizations on the chosen copy, and
noncollapse under arbitrary admissible further injections. -/
theorem printed_fifteen_rules_3_2_2 :
    (∀ {Y : Type v} (F : Pairs X → Y), MixedBorel arity (fun _ p => F (pair p)) →
      Nat.card Rule = 15 ∧
      (∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧
        (∃! r : Rule, ∀ a b : Pairs Xh, F (mapPair e a) = F (mapPair e b) ↔
          unorderedKey r a = unorderedKey r b) ∧
        ∀ s : Rule, MixedBorel arity (fun _ p => output s (pair p)) ∧
          ∀ a b, output s (mapPair e a) = output s (mapPair e b) ↔
            unorderedKey s a = unorderedKey s b) ∧
      (∀ r s : Rule, (∀ a b : Pairs X, output r a = output r b ↔
        output s a = output s b) → r = s) ∧
      (∀ (t : X ↪ X) (L : ENum → ENum), Measurable L →
        (∀ a (x : X), (denote a).1 = x.1 → (denote (L a)).1 = (t x).1) →
        ∀ r s : Rule,
          ((∀ a b : Pairs X, output r (mapPair t a) = output r (mapPair t b) ↔
            output s (mapPair t a) = output s (mapPair t b)) → r = s) ∧
          ((∀ a b : Pairs X, output r (mapPair t a) = output r (mapPair t b) ↔
            output s a = output s b) → r = s)) ∧
      (∀ (u : Xh ↪ X), BorelLift u → ∀ r s : Rule,
          ((∀ a b : Pairs Xh, output r (mapPair u a) = output r (mapPair u b) ↔
            output s (mapPair u a) = output s (mapPair u b)) → r = s) ∧
          ((∀ a b : Pairs Xh, output r (mapPair u a) = output r (mapPair u b) ↔
            unorderedKey s a = unorderedKey s b) → r = s)) ∧
      ∀ (t : Xh ↪ Xh) (L : ENum → ENum), Measurable L →
        (∀ a, denote (L a) = t (denote a)) → ∀ r s : Rule,
          ((∀ a b : Pairs Xh, unorderedKey r (mapPair t a) = unorderedKey r (mapPair t b) ↔
            unorderedKey s (mapPair t a) = unorderedKey s (mapPair t b)) → r = s) ∧
          ((∀ a b : Pairs Xh, unorderedKey r (mapPair t a) = unorderedKey r (mapPair t b) ↔
            unorderedKey s a = unorderedKey s b) → r = s)) ∧
    (∀ M : Model.{u}, AD M → ∀ g : M.obj, On M g (pairs M (space M)) (read M g) →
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
           actual M s p = actual M s q)) → r = s)) :=
  ⟨fun {_} F hf => printed_fifteen_rules_3_2_2_ZFC F hf,
    Internal.printed_fifteen_rules_3_2_2_AD⟩

end IU322
