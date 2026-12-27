import IU4103SimultaneousAttainment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.universes true
universe u
open IU4102 IU4103

#check IU4103.simultaneousAttainment
#check (IU4103.simultaneousAttainment : ∀ (V : Type u) [Membership V V], IU4103.target V)

-- Check the literal disjunction, its existential witnesses and the order of
-- all output quantifiers against the new named theorem by definitional equality.
#check (IU4103.simultaneousAttainment :
    ∀ (V : Type u) [Membership V V], ZF V → ∀ w : V, omega w → AD w →
    ∀ a : V, ord a → ¬ void a → emb (el a) (el w) →
    ∀ L : V, ladder w a L → ∀ C E Q : V, tower w a L C E Q →
    ∀ θ R : V, ord θ → rules R θ →
      (emb (fun T => ∃ p S Z, p ∈ R ∧ rule p S T Z ∧ ¬ ∃ d,
          le d a ∧ emb (row Q d) (el Z) ∧
            ∀ e, le e a → emb (row Q e) (el Z) → le e d) (el w) ∨
        (emb (el θ) (el w) ∧ ∃ β, ord β ∧ emb (el R) (el β))) →
      ∃ K, legal Q a θ R K ∧ ∀ U, sub U θ → ∃ d,
        (∃ j u, adm Q a θ R j ∧ sup j U u ∧ tail u a d) ∧
        (∀ e, (∃ j v, adm Q a θ R j ∧ sup j U v ∧ tail v a e) → le d e) ∧
        ∀ A, cls (row Q a) (meet K U) A → emb (el A) (row Q d))

#print IU4103.target
#print IU4103.countablyManyNoMaxTargets
#print IU4103.exceptional
#print IU4103.allows
#print IU4103.wellOrderable
#print IU4103.simultaneous
#print IU4102.rules
#print IU4102.legal
#print IU4102.meet
#print IU4102.cls
#print IU4102.sup
#print IU4102.tail
#print IU4102.adm
#print IU4102.cost
#print IU4102.tower
#print IU4102.emb
#check IU4103.targetOfTowerInputs
#check IU4102.Native.allHeightDiagram
#check IU4102.Native.transportPrefixGeometry
#check IU4102.Native.towerRowMono
#print axioms IU4103.simultaneousAttainment
