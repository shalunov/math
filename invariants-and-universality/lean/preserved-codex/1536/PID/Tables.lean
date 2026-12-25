import PID.Single
import PID.Weak
import PID.Closed

/-! §15.1.1, tensor assertions only, over a countable PID. The comparison
for shared sorts treats all operations at once. A largest arity is required
to be attained, which includes the nonemptiness requirement. -/

open scoped Cardinal
universe u
namespace PIDVariant
noncomputable section

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Countable R]
variable {a b : Cardinal.{u}}

/-- Under countable closure, set covers and both kinds of multilinear
covers exist at precisely the same family sizes. -/
theorem closed_cover_equivalences (P : Signature.{u}) [Countable P.sorts]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hp : b ^ ℵ₀ = b) (q : Cardinal.{u}) :
    (SetCover P a b q ↔ TensorCover R P a b q) ∧ (SetCover P a b q ↔ PureCover R P a b q) :=
  ⟨⟨fun h => (closed_to_pure R ha hab hp h).toOrdinary,fun h => h.toSet ha⟩,
    ⟨closed_to_pure R ha hab hp,fun h => h.toSet ha⟩⟩

theorem closed_number_equalities (P : Signature.{u}) [Countable P.sorts]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hp : b ^ ℵ₀ = b) :
    SetNumber P a b = TensorNumber R P a b ∧ SetNumber P a b = PureNumber R P a b :=
  ⟨congrArg sInf (Set.ext fun q => (closed_cover_equivalences R P ha hab hp q).1),
   congrArg sInf (Set.ext fun q => (closed_cover_equivalences R P ha hab hp q).2)⟩

theorem exact_no_output_reused_tensor_family (P : Signature.{u})
    [Countable P.sorts] [Countable P.Sym] {r : ℕ} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hp : b ^ ℵ₀ = b) (hn : HasLargestArity P r) (hno : NoOutputReused P) :
    TensorNumber R P a b = WeakNumber r a b ∧ PureNumber R P a b = WeakNumber r a b := by
  obtain ⟨h₁,h₂⟩ := closed_number_equalities R P ha hab hp
  have hw := weak_eq_set ha hab hp hn hno
  exact ⟨h₁.symm.trans hw.symm,h₂.symm.trans hw.symm⟩

theorem multiTensor_weak_eq {r : ℕ} (hr : 0 < r) (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hp : b ^ ℵ₀ = b) :
    MultiTensorNumber R r a b = WeakNumber r a b ∧
    PureMultiTensorNumber R r a b = WeakNumber r a b := by
  obtain ⟨h₁,h₂⟩ := multiTensor_number_eq_sorted (a := a) (b := b) R hr
  obtain ⟨hm,hno⟩ := multiTensor_profiles.{u} hr
  obtain ⟨h,h'⟩ := exact_no_output_reused_tensor_family R _ ha hab hp hm hno
  exact ⟨h₁.trans h,h₂.trans h'⟩

/-- The entire tensor display of §15.1.1 plus pure variants. The family
clause covers finite and countably infinite signatures and permits positive
arities down to one. No output is permitted in any input position. -/
theorem tables_tensors_exact (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    (∀ r : ℕ, 2 ≤ r → WeakNumber r a b ≤ MultiTensorNumber R r a b ∧
      MultiTensorNumber R r a b ≤ PureMultiTensorNumber R r a b) ∧
    (b ^ ℵ₀ = b →
      (∀ r : ℕ, 2 ≤ r → MultiTensorNumber R r a b = WeakNumber r a b ∧
        PureMultiTensorNumber R r a b = WeakNumber r a b) ∧
      (∀ (P : Signature.{u}) (_ : Countable P.sorts) (_ : Countable P.Sym) (r : ℕ),
        HasLargestArity P r → NoOutputReused P →
        TensorNumber R P a b = WeakNumber r a b ∧ PureNumber R P a b = WeakNumber r a b)) :=
  ⟨fun _ hr => multiTensor_weak_lower R (by omega) ha hab,
   fun hp => ⟨fun _ hr => multiTensor_weak_eq R (by omega) ha hab hp,
     fun P _ _ _ hn hno => exact_no_output_reused_tensor_family R P ha hab hp hn hno⟩⟩

#print axioms closed_cover_equivalences
#print axioms exact_no_output_reused_tensor_family
#print axioms multiTensor_weak_eq
#print axioms tables_tensors_exact
end
end PIDVariant
