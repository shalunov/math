import PID.Minimum

/-! The one-sort binary instance is the problem of non-unital non-associative
R-algebras. This file makes the underlying ring and both scalar laws explicit.
The two conversions preserve multiplication and the very same linear map. -/

open scoped Cardinal
universe u
namespace PIDVariant
noncomputable section

structure RProduct (R : Type u) [CommRing R] (a : Cardinal.{u}) where
  X : Type u
  size : #X ≤ a
  [ring : NonUnitalNonAssocRing X]
  [modR : Module R X]
  left : ∀ (r : R) (x y : X), (r • x) * y = r • (x * y)
  right : ∀ (r : R) (x y : X), x * (r • y) = r • (x * y)

attribute [instance] RProduct.ring RProduct.modR

variable {R : Type u} [CommRing R] {a b q : Cardinal.{u}}

def ProductReceives (pure : Bool) (A : RProduct R a) (H : RProduct R b) : Prop :=
  ∃ e : A.X →ₗ[R] H.X, (if pure then PureLinearEmbedding e else Function.Injective e) ∧
    ∀ x y, e x * e y = e (x * y)

def ProductCover (R : Type u) [CommRing R] (pure : Bool) (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → RProduct R b),
    ∀ A : RProduct R a, ∃ i, ProductReceives pure A (host i)

def ProductNumber (R : Type u) [CommRing R] (pure : Bool) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | ProductCover R pure a b q}

namespace RProduct

variable {X : Type u}

def pair (x y : X) (i : Fin 2) : X := if i = 0 then x else y

theorem pair_eta (z : Fin 2 → X) : pair (z 0) (z 1) = z := by
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> rfl

theorem pair_left (x y z : X) : Function.update (pair x y) 0 z = pair z y := by
  rw [← pair_eta (Function.update _ _ _), Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  rfl

theorem pair_right (x y z : X) : Function.update (pair x y) 1 z = pair x z := by
  rw [← pair_eta (Function.update _ _ _), Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  rfl

variable [AddCommGroup X] [Module R X]

def fromMap (m : MultilinearMap R (fun _ : Fin 2 => X) X) (h : #X ≤ a) :
    RProduct R a where
  X := X
  size := h
  ring := {
    __ := (inferInstance : AddCommGroup X)
    mul := fun x y => m (pair x y)
    left_distrib := fun x y z => by simpa only [pair_right] using! m.map_update_add (pair x y) 1 y z
    right_distrib := fun x y z => by simpa only [pair_left] using! m.map_update_add (pair x z) 0 x y
    zero_mul := fun y => by simpa only [pair_left] using! m.map_update_zero (pair y y) 0
    mul_zero := fun x => by simpa only [pair_right] using! m.map_update_zero (pair x x) 1 }
  modR := inferInstance
  left r x y := by simpa only [pair_left] using! m.map_update_smul (pair x y) 0 r x
  right r x y := by simpa only [pair_right] using! m.map_update_smul (pair x y) 1 r y

def toMap (A : RProduct R a) : MultilinearMap R (fun _ : Fin 2 => A.X) A.X where
  toFun x := x 0 * x 1
  map_update_add' x i y z := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [add_mul, mul_add]
  map_update_smul' x i r y := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [A.left, A.right]

def asSorted (A : RProduct R a) : Tensors R oneSortedBinarySignature a where
  X _ := A.X
  size _ := A.size
  op _ := A.toMap

def ofSorted (A : Tensors R oneSortedBinarySignature a) : RProduct R a :=
  fromMap (X := A.X PUnit.unit) (A.op PUnit.unit) (A.size _)

end RProduct

namespace RProduct

theorem read_product (A : RProduct R a) (H : Tensors R oneSortedBinarySignature b)
    (e : A.X →ₗ[R] H.X PUnit.unit)
    (h : ∀ x, H.op PUnit.unit (fun i => e (x i)) = e (A.toMap x)) :
    ∀ x y, H.op PUnit.unit (pair (e x) (e y)) = e (x * y) := by
  intro x y
  have hh := h (pair x y)
  rw [← pair_eta (fun i => e (pair x y i))] at hh
  exact hh

theorem read_tensor (A : Tensors R oneSortedBinarySignature a) (H : RProduct R b)
    (e : A.X PUnit.unit →ₗ[R] H.X)
    (h : ∀ x y, e x * e y = e (A.op PUnit.unit (pair x y))) :
    ∀ x : Fin 2 → A.X PUnit.unit, H.toMap (fun i => e (x i)) = e (A.op PUnit.unit x) := by
  intro x
  change e (x 0) * e (x 1) = _
  rw [h]
  rw [pair_eta]

end RProduct

theorem product_cover_iff_sorted :
    ProductCover R false a b q ↔ TensorCover R oneSortedBinarySignature a b q := by
  constructor
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => (H i).asSorted,fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH (RProduct.ofSorted A)
    exact ⟨i,fun _ => e,fun _ => he,fun | PUnit.unit => RProduct.read_tensor A (H i) e h⟩
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => RProduct.ofSorted (H i),fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH A.asSorted
    exact ⟨i,e PUnit.unit,he PUnit.unit,RProduct.read_product A (H i) (e PUnit.unit) (h PUnit.unit)⟩

theorem pure_product_cover_iff_sorted :
    ProductCover R true a b q ↔ PureCover R oneSortedBinarySignature a b q := by
  constructor
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => (H i).asSorted,fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH (RProduct.ofSorted A)
    exact ⟨i,fun _ => e,fun _ => he,fun | PUnit.unit => RProduct.read_tensor A (H i) e h⟩
  · rintro ⟨I,hI,H,hH⟩
    refine ⟨I,hI,fun i => RProduct.ofSorted (H i),fun A => ?_⟩
    obtain ⟨i,e,he,h⟩ := hH A.asSorted
    exact ⟨i,e PUnit.unit,he PUnit.unit,RProduct.read_product A (H i) (e PUnit.unit) (h PUnit.unit)⟩

theorem product_minima (R : Type u) [CommRing R] (hab : a ≤ b) :
    IsLeast {q | ProductCover R false a b q} (ProductNumber R false a b) ∧
    IsLeast {q | ProductCover R true a b q} (ProductNumber R true a b) :=
  ⟨attained_inf ⟨_, product_cover_iff_sorted.mpr (tensor_minimum R _ hab).1⟩,
    attained_inf ⟨_, pure_product_cover_iff_sorted.mpr (pure_minimum R _ hab).1⟩⟩

#print axioms product_cover_iff_sorted
#print axioms pure_product_cover_iff_sorted
#print axioms product_minima
end
end PIDVariant
