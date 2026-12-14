module

public import Loss
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Geometric index coding: the incidence graph and equivariant fits. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Index
open Module Spectral
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

structure Frame (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  X : Submodule F V
  Y : Submodule F V
  split : IsCompl X Y

namespace Frame

def size (A : Frame F V) := finrank F A.X

def move (g : V ≃ₗ[F] W) (A : Frame F V) : Frame F W where
  X := A.X.map g.toLinearMap
  Y := A.Y.map g.toLinearMap
  split := (Submodule.orderIsoMapComap g).isCompl_iff.mp A.split

lemma size_move (g : V ≃ₗ[F] W) (A : Frame F V) : (A.move g).size = A.size :=
  (g.submoduleMap A.X).finrank_eq.symm

def below (A B : Frame F V) : Prop := A.X ≤ B.X ∧ B.Y ≤ A.Y

def cross (A B : Frame F V) : Prop := A.X ≤ B.Y ∧ B.X ≤ A.Y

lemma below_self (A : Frame F V) : A.below A := ⟨le_rfl,le_rfl⟩

lemma below_trans {A B C : Frame F V} (h : A.below B) (t : B.below C) : A.below C :=
  ⟨h.1.trans t.1, t.2.trans h.2⟩

lemma cross_below {A B C D : Frame F V} (h : A.below B) (t : C.below D) (r : B.cross D) :
    A.cross C := ⟨(h.1.trans r.1).trans t.2, (t.1.trans r.2).trans h.2⟩

lemma move_below (g : V ≃ₗ[F] W) {A B : Frame F V} (h : A.below B) :
    (A.move g).below (B.move g) := ⟨Submodule.map_mono h.1,Submodule.map_mono h.2⟩

lemma move_cross (g : V ≃ₗ[F] W) {A B : Frame F V} (h : A.cross B) :
    (A.move g).cross (B.move g) := ⟨Submodule.map_mono h.1,Submodule.map_mono h.2⟩

@[ext] theorem ext {A B : Frame F V} (hx : A.X = B.X) (hy : A.Y = B.Y) :
    A = B := by
  cases A
  cases B
  simp only at hx hy
  congr

@[simp] lemma move_trans {Z : Type*} [AddCommGroup Z] [Module F Z]
    (g : V ≃ₗ[F] W) (h : W ≃ₗ[F] Z) (A : Frame F V) :
    (A.move g).move h = A.move (g.trans h) := by
  ext1 <;> exact (Submodule.map_comp g.toLinearMap h.toLinearMap _).symm

@[simp] lemma move_refl (A : Frame F V) : A.move (.refl F V) = A := by
  ext1 <;> simp [move]

end Frame

abbrev Node (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (d : ℕ) :=
  {A : Frame F V // A.size = d}

namespace Node
variable {d : ℕ}

def move (g : V ≃ₗ[F] W) (A : Node F V d) : Node F W d :=
  ⟨A.val.move g,(Frame.size_move g A.val).trans A.property⟩

@[simp] lemma move_trans {Z : Type*} [AddCommGroup Z] [Module F Z]
    (g : V ≃ₗ[F] W) (h : W ≃ₗ[F] Z) (A : Node F V d) :
    (A.move g).move h = A.move (g.trans h) := Subtype.ext (A.val.move_trans g h)

end Node
end Index
