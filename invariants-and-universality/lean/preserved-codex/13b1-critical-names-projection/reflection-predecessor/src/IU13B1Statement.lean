import IU13B1Elementary
import IU13BModelBT

/-! The requested consistency assertion in the membership-model language.
The definition of Woodin uses <δ-strength for subsets of V_δ, tested by
set-sized elementary embeddings of arbitrarily high ranks. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

def Inaccessible (M : ZFCModel.{u}) (δ : M.obj) :=
  M.Card δ ∧ M.mem M.omega δ ∧ M.Cofinality δ δ ∧
  ∀ a, M.mem a δ → Small M δ (M.power a)

/-- Set-sized form of strength through λ for A. Use the same hierarchy
for the domain and both lower levels. Every height θ above δ is tested. -/
def Strength (M : ZFCModel.{u}) (δ A κ l : M.obj) :=
  ∀ θ, M.Ordinal θ → M.mem δ θ →
    ∃ H N j, levels M θ H ∧ M.isTrans N ∧
      Elementary M (M.app H θ) N j ∧
      M.mem A (M.app H θ) ∧ M.mem κ (M.app H θ) ∧
      (∀ i, M.mem i κ → M.app j i = i) ∧ M.mem l (M.app j κ) ∧
      M.sub (M.app H l) N ∧
      ∀ x, M.mem x (M.app H l) → (M.mem x A ↔ M.mem x (M.app j A))

def Woodin (M : ZFCModel.{u}) (δ : M.obj) :=
  Inaccessible M δ ∧ ∃ H, levels M δ H ∧
    ∀ A, M.sub A (M.app H δ) → ∃ κ, M.mem κ δ ∧ M.Card κ ∧ M.mem M.omega κ ∧
      ∀ l, M.mem κ l → M.mem l δ → Strength M δ A κ l

def Premise (M : ZFCModel.{u}) : Prop :=
  ∃ δ k, Woodin M δ ∧ M.mem δ k ∧ Measurable M k

/-- An assertion, without an inhabitant supplied by this definition. -/
def Printed : Prop :=
  IU16410.Consistent Premise → IU16410.Consistent IU13B.ModelBT.Conclusion

end IU13B1.Large
