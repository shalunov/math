import IUFixedBounded

/-!
Choice in the form of an ordinal enumeration. Its graph is required to be
a bijection, including the condition that every entry has the stated type.
The weaker predicate `Inj` only inspects entries in the stated rectangle.
-/

set_option autoImplicit false

namespace IU1081
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional

def Inj (X Y F : ZFSet.{0}) : Prop :=
  (∀ x ∈ X, ∃ y ∈ Y, pair x y ∈ F) ∧
  (∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Y, pair x y ∈ F → pair x z ∈ F → y = z) ∧
  (∀ y ∈ Y, ∀ x ∈ X, ∀ z ∈ X, pair x y ∈ F → pair z y ∈ F → x = z)

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:25 " ⟹ₘ " => implies

def injF (X Y F : Tm) : Fm :=
  (Ab X fun x => Eb Y fun y => pack x y ∊ₘ F) ∧ₘ
  (Ab X fun x => Ab Y fun y => Ab Y fun z =>
    pack x y ∊ₘ F ⟹ₘ pack x z ∊ₘ F ⟹ₘ y ≐ₘ z) ∧ₘ
  (Ab Y fun y => Ab X fun x => Ab X fun z =>
    pack x y ∊ₘ F ⟹ₘ pack z y ∊ₘ F ⟹ₘ x ≐ₘ z)

def transitiveF (X : Tm) : Fm :=
  Ab X fun y => Ab y fun z => z ∊ₘ X

def ordinalF (X : Tm) : Fm :=
  transitiveF X ∧ₘ Ab X fun y => transitiveF y

def wellOrderAxiom : Formula :=
  (A fun X => E fun D => ordinalF D ∧ₘ E fun F =>
    injF X D F ∧ₘ
    (Ab D fun y => Eb X fun x => pack x y ∊ₘ F) ∧ₘ
    (Ab F fun e => Eb X fun x => Eb D fun y => e ≐ₘ pack x y)) 0

theorem wellOrderClosed : wellOrderAxiom.Scoped 0 := by decide

theorem wellOrder_of_realize {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : wellOrderAxiom.Realize M []) {X : ZFSet.{0}} (hx : X ∈ M) :
    ∃ D ∈ M, D.IsOrdinal ∧ ∃ F ∈ M, Inj X D F ∧
      (∀ y ∈ D, ∃ x ∈ X, pair x y ∈ F) ∧ F ⊆ prod X D := by
  have ev := (realize_iff P (hM.base P) _ wellOrderClosed).mp h
  have e : ∃ D ∈ M, ((∀ y ∈ D, ∀ z ∈ y, z ∈ D) ∧
      ∀ y ∈ D, ∀ z ∈ y, ∀ t ∈ z, t ∈ y) ∧
      ∃ F ∈ M, Inj X D F ∧ (∀ y ∈ D, ∃ x ∈ X, pair x y ∈ F) ∧
        ∀ e ∈ F, ∃ x ∈ X, ∃ y ∈ D, e = pair x y := ev _ hx
  obtain ⟨D,hD,⟨tr,tr'⟩,F,hF,f,sur,sub⟩ := e
  refine ⟨D,hD,isOrdinal_iff_forall_mem_isTransitive.mpr ⟨?_,?_⟩,F,hF,f,sur,?_⟩
  · exact fun y hy _ hz => tr y hy _ hz
  · exact fun y hy z hz _ ht => tr' y hy z hz _ ht
  · exact fun {e} he => mem_prod.mpr (sub e he)

end IU1081
