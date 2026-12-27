import GRRead

/-! Transfer the frozen Classes conclusions to the actual prefix projections.
The second central window is used only in the birth branch. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan Symbolic History Window
variable (P : Plan)

def originalCentral (w : Word Bits 1) (x y : FirstRow P) :=
  ∀ i : Fin P.firstLength, central P.p₀ P.first.J P.firstLength i.val →
    firstLetter P w x i = firstLetter P w y i

theorem original_class (w : Word Bits 1) (x y : FirstRow P) :
    originalCentral P w x y ↔
      (firstRoster P).project (by decide : 1 ≤ 2) x = (firstRoster P).project (by decide : 1 ≤ 2) y := by
  have H := (P.shape 0 start).classes P.U₀ (P.shape_ok 0 start) P.hp₀ P.hp₁
  rw [first_class]
  unfold originalCentral
  simp only [first_at]
  exact H.2.2.1 (firstDecode P x) (firstDecode P y)

variable (a : Angle) (s : Pos) (hs : s.val = P.oldRows)
    (past : List (Pos × Pos × Pos)) (T : Trees)

def productWindow (x y : NextRow P s) :=
  ∀ i : (P.S a).pos P.p₁, ∀ j : Fin P.firstLength,
    central P.p₀ P.first.J P.firstLength j.val →
    joined P a s hs past T x i j = joined P a s hs past T y i j

def birthWindow (x y : NextRow P s) :=
  ∀ i : (P.S a).pos P.p₁, central P.p₁ (P.S a).J ((P.S a).nextLength P.p₁) i.val →
    ∀ j : Fin P.firstLength, joined P a s hs past T x i j = joined P a s hs past T y i j

theorem product_class (x y : NextRow P s) :
    productWindow P a s hs past T x y ↔
      (nextRoster P s hs).project (by decide : 1 ≤ 3) x =
        (nextRoster P s hs).project (by decide : 1 ≤ 3) y := by
  obtain ⟨_,_,_,_,_,_,_,_,H,_⟩ := (P.S a).classes P.U₀ (P.shape_ok 1 a) P.hp₀ P.hp₁
  rw [next_class]
  unfold productWindow
  simp only [joined_at]
  exact (H (birthBit T)).2.2.1 (P.nextEquiv s hs x) (P.nextEquiv s hs y)

theorem birth_q (hT : birthBit T = true) (x y : NextRow P s) :
    birthWindow P a s hs past T x y ↔
      (P.S a).q (P.nextEquiv s hs x) = (P.S a).q (P.nextEquiv s hs y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,H,_⟩ := (P.S a).classes P.U₀ (P.shape_ok 1 a) P.hp₀ P.hp₁
  unfold birthWindow
  simp only [joined_at,hT]
  exact H (P.nextEquiv s hs x) (P.nextEquiv s hs y)

theorem birth_class (hT : birthBit T = true) (x y : NextRow P s) :
    birthWindow P a s hs past T x y ↔
      (nextRoster P s hs).project (by decide : 2 ≤ 3) x =
        (nextRoster P s hs).project (by decide : 2 ≤ 3) y :=
  (birth_q P a s hs past T hT x y).trans (next_q P s hs a x y).symm

theorem joined_injective : Injective (joined P a s hs past T) := by
  obtain ⟨_,_,_,_,_,_,_,_,H,_⟩ := (P.S a).classes P.U₀ (P.shape_ok 1 a) P.hp₀ P.hp₁
  intro x y he
  apply (P.nextEquiv s hs).injective
  apply (H (birthBit T)).1
  funext p
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective p
  exact (joined_at P a s hs past T x i j).symm.trans
    ((congrFun (congrFun he i) j).trans (joined_at P a s hs past T y i j))

end ToralAbC.Nested.Graded
