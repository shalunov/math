import PID.Tables
import PID.Product
import PID.Upper

/-! Remark §15.3.6 (uni:variant), its two referenced theorems in the
stated tensor scope, and attainment of the universality numbers. -/

open scoped Cardinal
universe u
namespace PIDVariant
noncomputable section

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Countable R]
variable {a b : Cardinal.{u}}

/-- §15.3.1. Arbitrary positive finite arities, arbitrary reuse of sorts,
and arbitrary infinite guest and host bounds. There is one common map per
sort. The return condition uses positions, which may have the same sort. -/
theorem preserving_signature_exact (P : Signature.{u}) [Countable P.sorts] [Countable P.Sym]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    (SetNumber P a b ≤ TensorNumber R P a b ∧
      TensorNumber R P a b ≤ PureNumber R P a b ∧
      PureNumber R P a b ≤ BinaryNumber a b) ∧
    (b ^ ℵ₀ = b →
      SetNumber P a b = TensorNumber R P a b ∧
      SetNumber P a b = PureNumber R P a b) ∧
    (SortedReturns P →
      SetNumber P a b = BinaryNumber a b ∧
      TensorNumber R P a b = BinaryNumber a b ∧
      PureNumber R P a b = BinaryNumber a b) := by
  obtain ⟨h₁,h₂⟩ := signature_lower R P ha hab
  have h₃ : PureNumber R P a b ≤ BinaryNumber a b :=
    (pure_minimum R P hab).2 (binary_to_pure R ha hab (binary_minimum ha hab).1)
  refine ⟨⟨h₁,h₂,h₃⟩,closed_number_equalities R P ha hab,fun hret => ?_⟩
  have he := set_number_return P ha hab hret
  exact ⟨he,le_antisymm (h₂.trans h₃) (he.ge.trans h₁),
    le_antisymm h₃ (he.ge.trans (h₁.trans h₂))⟩

theorem binary_algebra_number (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    TensorNumber R oneSortedBinarySignature a b = BinaryNumber a b ∧
    PureNumber R oneSortedBinarySignature a b = BinaryNumber a b :=
  ((preserving_signature_exact R oneSortedBinarySignature ha hab).2.2
    single_binary_signature_returns).2

/-- The explicit nonunital nonassociative ring corollary over R. -/
theorem product_number (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    ProductNumber R false a b = BinaryNumber a b ∧
    ProductNumber R true a b = BinaryNumber a b := by
  obtain ⟨h,h'⟩ := binary_algebra_number R ha hab
  have h₁ : ProductNumber R false a b = TensorNumber R oneSortedBinarySignature a b :=
    congrArg sInf (Set.ext fun _ => product_cover_iff_sorted)
  have h₂ : ProductNumber R true a b = PureNumber R oneSortedBinarySignature a b :=
    congrArg sInf (Set.ext fun _ => pure_product_cover_iff_sorted)
  exact ⟨h₁.trans h,h₂.trans h'⟩

/-- All numbers occurring in the two displays are attained minima. -/
theorem variant_minima (R : Type u) [CommRing R] (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    IsLeast {q | BinaryCover a b q} (BinaryNumber a b) ∧
    (∀ (P : Signature.{u}) (_ : Countable P.sorts) (_ : Countable P.Sym),
      IsLeast {q | SetCover P a b q} (SetNumber P a b) ∧
      IsLeast {q | TensorCover R P a b q} (TensorNumber R P a b) ∧
      IsLeast {q | PureCover R P a b q} (PureNumber R P a b)) ∧
    (∀ r : ℕ, 0 < r →
      IsLeast {q | WeakCover r a b q} (WeakNumber r a b) ∧
      IsLeast {q | MultiTensorCover R r a b q} (MultiTensorNumber R r a b) ∧
      IsLeast {q | PureMultiTensorCover R r a b q} (PureMultiTensorNumber R r a b)) ∧
    IsLeast {q | ProductCover R false a b q} (ProductNumber R false a b) ∧
    IsLeast {q | ProductCover R true a b q} (ProductNumber R true a b) :=
  ⟨binary_minimum ha hab,
    fun P _ _ => ⟨set_minimum P ha hab,tensor_minimum R P hab,pure_minimum R P hab⟩,
    fun r hr => ⟨weak_minimum r ha hab,multiTensor_minima R hr hab⟩,
    product_minima R hab⟩

/-- §15.3.6. Same-signature universality and the tensor assertions of
Tables, tensors and groups, for every countable principal ideal domain. -/
theorem uni_variant (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    (∀ (P : Signature.{u}) (_ : Countable P.sorts) (_ : Countable P.Sym),
      (SetNumber P a b ≤ TensorNumber R P a b ∧
        TensorNumber R P a b ≤ PureNumber R P a b ∧
        PureNumber R P a b ≤ BinaryNumber a b) ∧
      (b ^ ℵ₀ = b →
        SetNumber P a b = TensorNumber R P a b ∧
        SetNumber P a b = PureNumber R P a b) ∧
      (SortedReturns P →
        SetNumber P a b = BinaryNumber a b ∧
        TensorNumber R P a b = BinaryNumber a b ∧
        PureNumber R P a b = BinaryNumber a b)) ∧
    (ProductNumber R false a b = BinaryNumber a b ∧
      ProductNumber R true a b = BinaryNumber a b) ∧
    (∀ r : ℕ, 2 ≤ r → WeakNumber r a b ≤ MultiTensorNumber R r a b ∧
      MultiTensorNumber R r a b ≤ PureMultiTensorNumber R r a b) ∧
    (b ^ ℵ₀ = b →
      (∀ r : ℕ, 2 ≤ r → MultiTensorNumber R r a b = WeakNumber r a b ∧
        PureMultiTensorNumber R r a b = WeakNumber r a b) ∧
      (∀ (P : Signature.{u}) (_ : Countable P.sorts) (_ : Countable P.Sym) (r : ℕ),
        HasLargestArity P r → NoOutputReused P →
        TensorNumber R P a b = WeakNumber r a b ∧ PureNumber R P a b = WeakNumber r a b)) :=
  ⟨fun P _ _ => preserving_signature_exact R P ha hab,
    product_number R ha hab,tables_tensors_exact R ha hab⟩

#print axioms preserving_signature_exact
#print axioms binary_algebra_number
#print axioms product_number
#print axioms variant_minima
#print axioms uni_variant
end
end PIDVariant
