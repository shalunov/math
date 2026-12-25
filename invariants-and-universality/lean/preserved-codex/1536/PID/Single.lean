import PID.Minimum

/-! Single tensors. Each ordered input has its own module and the output
has a separate module, with no relations imposed among these modules.
Index the inputs by some i, and the output by none. -/

open scoped Cardinal
universe u
namespace PIDVariant
noncomputable section

abbrev Axis (r : ℕ) : Type u := Option (ULift.{u} (Fin r))
abbrev axis {r : ℕ} (i : Fin r) : Axis.{u} r := some ⟨i⟩

structure MultiTensor (R : Type u) [CommRing R] (r : ℕ) (a : Cardinal.{u}) where
  X : Axis.{u} r → Type u
  size : ∀ i, #(X i) ≤ a
  [add : ∀ i, AddCommGroup (X i)]
  [modR : ∀ i, Module R (X i)]
  op : MultilinearMap R (fun i : Fin r => X (axis i)) (X none)

attribute [instance] MultiTensor.add MultiTensor.modR

variable {R : Type u} [CommRing R] {r : ℕ} {a b q : Cardinal.{u}}

def MultiReceives (A : MultiTensor R r a) (H : MultiTensor R r b) : Prop :=
  ∃ e : ∀ s, A.X s →ₗ[R] H.X s, (∀ s, Function.Injective (e s)) ∧
    ∀ x, H.op (fun i => e (axis i) (x i)) = e none (A.op x)

def PureMultiReceives (A : MultiTensor R r a) (H : MultiTensor R r b) : Prop :=
  ∃ e : ∀ s, A.X s →ₗ[R] H.X s, (∀ s, PureLinearEmbedding (e s)) ∧
    ∀ x, H.op (fun i => e (axis i) (x i)) = e none (A.op x)

def MultiTensorCover (R : Type u) [CommRing R] (r : ℕ) (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → MultiTensor R r b),
    ∀ A : MultiTensor R r a, ∃ i, MultiReceives A (host i)

def PureMultiTensorCover (R : Type u) [CommRing R] (r : ℕ) (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → MultiTensor R r b),
    ∀ A : MultiTensor R r a, ∃ i, PureMultiReceives A (host i)

def MultiTensorNumber (R : Type u) [CommRing R] (r : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | MultiTensorCover R r a b q}

def PureMultiTensorNumber (R : Type u) [CommRing R] (r : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | PureMultiTensorCover R r a b q}

abbrev multiTensorSignature (r : ℕ) (hr : 0 < r) : Signature.{u} where
  sorts := Axis.{u} r
  Sym := PUnit.{u+1}
  arity := fun _ => r
  positive := fun _ => hr
  input := fun _ i => axis i
  output := fun _ => none

theorem multiTensor_profiles (hr : 0 < r) :
    HasLargestArity (multiTensorSignature.{u} r hr) r ∧
      NoOutputReused (multiTensorSignature.{u} r hr) :=
  ⟨⟨fun _ => le_rfl, PUnit.unit, rfl⟩, fun _ _ _ => nofun⟩

def MultiTensor.toSorted (hr : 0 < r) (A : MultiTensor R r a) :
    Tensors R (multiTensorSignature r hr) a where
  X := A.X
  size := A.size
  op _ := A.op

def MultiTensor.ofSorted {hr : 0 < r} (A : Tensors R (multiTensorSignature r hr) a) :
    MultiTensor R r a where
  X := A.X
  size := A.size
  op := A.op PUnit.unit

theorem multiTensor_cover_iff_sorted (hr : 0 < r) :
    MultiTensorCover R r a b q ↔ TensorCover R (multiTensorSignature r hr) a b q := by
  constructor
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => (H i).toSorted hr,fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH (MultiTensor.ofSorted A)
    exact ⟨i,e,he,fun | PUnit.unit => h⟩
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => MultiTensor.ofSorted (H i),fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH (A.toSorted hr)
    exact ⟨i,e,he,h PUnit.unit⟩

theorem pureMultiTensor_cover_iff_sorted (hr : 0 < r) :
    PureMultiTensorCover R r a b q ↔ PureCover R (multiTensorSignature r hr) a b q := by
  constructor
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => (H i).toSorted hr,fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH (MultiTensor.ofSorted A)
    exact ⟨i,e,he,fun | PUnit.unit => h⟩
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => MultiTensor.ofSorted (H i),fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH (A.toSorted hr)
    exact ⟨i,e,he,h PUnit.unit⟩

theorem multiTensor_number_eq_sorted (R : Type u) [CommRing R] (hr : 0 < r) :
    MultiTensorNumber R r a b = TensorNumber R (multiTensorSignature r hr) a b ∧
    PureMultiTensorNumber R r a b = PureNumber R (multiTensorSignature r hr) a b :=
  ⟨congrArg sInf (Set.ext fun _ => multiTensor_cover_iff_sorted hr),
    congrArg sInf (Set.ext fun _ => pureMultiTensor_cover_iff_sorted hr)⟩

theorem multiTensor_minima (R : Type u) [CommRing R] (hr : 0 < r) (hab : a ≤ b) :
    IsLeast {q | MultiTensorCover R r a b q} (MultiTensorNumber R r a b) ∧
    IsLeast {q | PureMultiTensorCover R r a b q} (PureMultiTensorNumber R r a b) :=
  ⟨attained_inf ⟨_, (multiTensor_cover_iff_sorted hr).mpr (tensor_minimum R _ hab).1⟩,
    attained_inf ⟨_, (pureMultiTensor_cover_iff_sorted hr).mpr (pure_minimum R _ hab).1⟩⟩

theorem multiTensor_weak_lower (R : Type u) [CommRing R] [Nontrivial R] [Countable R]
    (hr : 0 < r) (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    WeakNumber r a b ≤ MultiTensorNumber R r a b ∧
    MultiTensorNumber R r a b ≤ PureMultiTensorNumber R r a b := by
  obtain ⟨hm,hp⟩ := multiTensor_minima R hr hab
  exact ⟨(weak_minimum r ha hab).2
    (((multiTensor_cover_iff_sorted hr).mp hm.1).toWeak ha PUnit.unit),
    hm.2 ((multiTensor_cover_iff_sorted hr).mpr
      ((pureMultiTensor_cover_iff_sorted hr).mp hp.1).toOrdinary)⟩

#print axioms multiTensor_minima
#print axioms multiTensor_number_eq_sorted
#print axioms multiTensor_weak_lower
end
end PIDVariant
