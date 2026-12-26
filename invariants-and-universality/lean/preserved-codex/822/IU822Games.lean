import IU822Base
namespace IU822Internal
universe u
variable {M : Type u} [L.Structure M]

def history (h n : M) : Prop := ∃ w, omega w ∧ mem n w ∧ graph h n w

def strategy (s : M) : Prop :=
  ∃ w D, omega w ∧ (∀ h, mem h D ↔ ∃ n, history h n) ∧ graph s D w

def prefixOf (z h n : M) : Prop :=
  history h n ∧ ∀ i, mem i n → ∀ b, app h i b ↔ app z i b

def followsI (z s : M) : Prop :=
  ∀ k, nat k → ∃ n h b, add k k n ∧ prefixOf z h n ∧ app s h b ∧ app z n b

def followsII (z s : M) : Prop :=
  ∀ k, nat k → ∃ m n h b, add k k m ∧ succ m n ∧
    prefixOf z h n ∧ app s h b ∧ app z n b

def row (A r d : M) : Prop := ∃ p, orderedPair p r d ∧ mem p A

def internalAD (M : Type u) [L.Structure M] : Prop :=
  ∀ P : M, (∀ z : M, mem z P → baire z) →
    ∃ s : M, strategy s ∧
      ((∀ z : M, baire z → followsI z s → mem z P) ∨
       (∀ z : M, baire z → followsII z s → ¬ mem z P))
end IU822Internal
