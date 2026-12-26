import IU931HyperDefs

namespace InvariantsUniversality.ProductsAndOrbit931
open Set HKLTerminal

universe u

def hyperConfig {X : Type u} (v : Baire → X) (e : ℕ → ℕ → Baire → ℕ → X)
    (b : ℕ → ℕ → Baire → Baire) (a : ℕ → ℕ) (n : ℕ)
    (p : Baire → Baire) (q : ℕ → Baire → Baire) (B : Set X) : Prop :=
  finiteRead a n p ∧ (∀ m < n, finiteRead a n (q m)) ∧ (∀ x, v (p x) ∈ B) ∧
    ∀ m < n, ∀ x i, e m (a m) (q m x) i = v (p (b m i x))

def hyperLive {X : Type u} (v : Baire → X) (e : ℕ → ℕ → Baire → ℕ → X)
    (b : ℕ → ℕ → Baire → Baire) (a : ℕ → ℕ) (n : ℕ)
    (p : Baire → Baire) (q : ℕ → Baire → Baire) (B : Set X) : Prop :=
  ∃ p' q', hyperConfig v e b a n p' q' B ∧
    (∀ x, cutOut n (p' x) = cutOut n (p x)) ∧
    ∀ m < n, ∀ x, cutOut n (q' m x) = cutOut n (q m x)

def hyperHeads {X : Type u} (v : Baire → X) (e : ℕ → ℕ → Baire → ℕ → X)
    (b : ℕ → ℕ → Baire → Baire) (a : ℕ → ℕ) (n : ℕ)
    (p : Baire → Baire) (q : ℕ → Baire → Baire) (B : Set X) (s : Baire) : Set X :=
  {y | ∃ p' q', hyperConfig v e b a n p' q' B ∧
    (∀ x, cutOut n (p' x) = cutOut n (p x)) ∧
    (∀ m < n, ∀ x, cutOut n (q' m x) = cutOut n (q m x)) ∧ v (p' s) = y}

end InvariantsUniversality.ProductsAndOrbit931
