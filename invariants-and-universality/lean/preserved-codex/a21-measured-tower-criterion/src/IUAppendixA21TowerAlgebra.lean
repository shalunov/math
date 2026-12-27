import Lean

/-!
Independent downstream algebra for Appendix A.2.1, lines 254–279.
The concrete point maps and return maps are separate from their eventual
measure-preserving and almost-everywhere transport. The last theorem can
be applied directly on the measure algebra, not just on points.
-/

namespace IUAppendixA21TowerAlgebra

universe u v
variable {X : Type u} {Y : Type v}

/-- An invertible map, with its actual inverse, independent of a measure. -/
structure Auto (X : Type u) (Y : Type v) where
  toFun : X → Y
  invFun : Y → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

instance : CoeFun (Auto X Y) (fun _ => X → Y) :=
  ⟨Auto.toFun⟩

def Conjugates (C : Auto X Y) (T : Auto X X) (U : Auto Y Y) : Prop :=
  ∀ x, C (T x) = U (C x)

/-- The printed two-level tower: the base acts only on crossing back to zero. -/
def tower (T : Auto X X) : Auto (X × Bool) (X × Bool) where
  toFun z := if z.2 then (T z.1, false) else (z.1, true)
  invFun z := if z.2 then (z.1, false) else (T.invFun z.1, true)
  left_inv z := by
    cases z with
    | mk x b =>
      cases b <;> simp [T.left_inv]
  right_inv z := by
    cases z with
    | mk x b =>
      cases b <;> simp [T.right_inv]

theorem tower_square (T : Auto X X) (z : X × Bool) :
    tower T (tower T z) = (T z.1, z.2) := by
  cases z with
  | mk x b => cases b <;> rfl

def liftBoth (C : Auto X Y) : Auto (X × Bool) (Y × Bool) where
  toFun z := (C z.1, z.2)
  invFun z := (C.invFun z.1, z.2)
  left_inv z := by
    cases z with
    | mk x b =>
      change (C.invFun (C x), b) = (x, b)
      rw [C.left_inv]
  right_inv z := by
    cases z with
    | mk y b =>
      change (C (C.invFun y), b) = (y, b)
      rw [C.right_inv]

theorem tower_conjugates_of_base (C : Auto X Y) (T : Auto X X) (U : Auto Y Y)
    (h : Conjugates C T U) : Conjugates (liftBoth C) (tower T) (tower U) := by
  intro z
  cases z with
  | mk x b =>
    cases b
    · rfl
    · change (C (T x), false) = (U (C x), false)
      rw [h x]

/-- Restrict an actual conjugator and its actual inverse to a matched level. -/
def levelTrace (C : Auto (X × Bool) (Y × Bool)) (b d : Bool)
    (image : ∀ x, (C (x, b)).2 = d)
    (inverseImage : ∀ y, (C.invFun (y, d)).2 = b) : Auto X Y where
  toFun x := (C (x, b)).1
  invFun y := (C.invFun (y, d)).1
  left_inv x := by
    change (C.invFun ((C (x, b)).1, d)).1 = x
    have h : ((C (x, b)).1, d) = C (x, b) :=
      Prod.ext rfl (image x).symm
    rw [h, C.left_inv]
  right_inv y := by
    change (C ((C.invFun (y, d)).1, b)).1 = y
    have h : ((C.invFun (y, d)).1, b) = C.invFun (y, d) :=
      Prod.ext rfl (inverseImage y).symm
    rw [h, C.right_inv]

theorem returns_conjugate_on_matched_level
    (T : Auto X X) (U : Auto Y Y) (C : Auto (X × Bool) (Y × Bool))
    (h : Conjugates C (tower T) (tower U)) (b d : Bool)
    (image : ∀ x, (C (x, b)).2 = d)
    (inverseImage : ∀ y, (C.invFun (y, d)).2 = b) :
    Conjugates (levelTrace C b d image inverseImage) T U := by
  intro x
  have h₂ : C (tower T (tower T (x, b))) =
      tower U (tower U (C (x, b))) :=
    (h (tower T (x, b))).trans (congrArg (tower U).toFun (h (x, b)))
  rw [tower_square, tower_square] at h₂
  exact congrArg Prod.fst h₂

def disjoint (T : Auto X X) (U : Auto Y Y) : Auto (Sum X Y) (Sum X Y) where
  toFun
    | .inl x => .inl (T x)
    | .inr y => .inr (U y)
  invFun
    | .inl x => .inl (T.invFun x)
    | .inr y => .inr (U.invFun y)
  left_inv z := by
    cases z with
    | inl x =>
      change Sum.inl (T.invFun (T x)) = Sum.inl x
      rw [T.left_inv]
    | inr y =>
      change Sum.inr (U.invFun (U y)) = Sum.inr y
      rw [U.left_inv]
  right_inv z := by
    cases z with
    | inl x =>
      change Sum.inl (T (T.invFun x)) = Sum.inl x
      rw [T.right_inv]
    | inr y =>
      change Sum.inr (U (U.invFun y)) = Sum.inr y
      rw [U.right_inv]

/-- Use the given conjugacy forward, and the first automorphism after its inverse back. -/
def swapRoot (T : Auto X X) (C : Auto X Y) : Auto (Sum X Y) (Sum X Y) where
  toFun
    | .inl x => .inr (C x)
    | .inr y => .inl (T (C.invFun y))
  invFun
    | .inl x => .inr (C (T.invFun x))
    | .inr y => .inl (C.invFun y)
  left_inv z := by
    cases z with
    | inl x =>
      change Sum.inl (C.invFun (C x)) = Sum.inl x
      rw [C.left_inv]
    | inr y =>
      change Sum.inr (C (T.invFun (T (C.invFun y)))) = Sum.inr y
      rw [T.left_inv, C.right_inv]
  right_inv z := by
    cases z with
    | inl x =>
      change Sum.inl (T (C.invFun (C (T.invFun x)))) = Sum.inl x
      rw [C.left_inv, T.right_inv]
    | inr y =>
      change Sum.inr (C (C.invFun y)) = Sum.inr y
      rw [C.right_inv]

theorem swap_root_of_conjugacy (T : Auto X X) (U : Auto Y Y) (C : Auto X Y)
    (h : Conjugates C T U) (z : Sum X Y) :
    swapRoot T C (swapRoot T C z) = disjoint T U z := by
  cases z with
  | inl x =>
    change Sum.inl (T (C.invFun (C x))) = Sum.inl (T x)
    rw [C.left_inv]
  | inr y =>
    change Sum.inr (C (T (C.invFun y))) = Sum.inr (U y)
    rw [h (C.invFun y), C.right_inv]

/-- The actual four-level map in the easy direction, with prescribed root. -/
theorem doubled_tower_swap_root_of_base
    (T : Auto X X) (U : Auto Y Y) (C : Auto X Y) (h : Conjugates C T U)
    (z : Sum (X × Bool) (Y × Bool)) :
    swapRoot (tower T) (liftBoth C) (swapRoot (tower T) (liftBoth C) z) =
      disjoint (tower T) (tower U) z :=
  swap_root_of_conjugacy (tower T) (tower U) (liftBoth C)
    (tower_conjugates_of_base C T U h) z

theorem square_commutes {E : Type u} {R S : E → E}
    (square : ∀ x, S (S x) = R x) (x : E) : S (R x) = R (S x) := by
  rw [← square x, ← square (S x)]

/-- Two nontrivial square-invariant events interchanged by R obstruct any
injective square root fixing bottom and top. E can be the actual algebra of
measurable events modulo null sets. Its square-invariant events must already
have been classified; this lemma does not assume representative points. -/
theorem no_square_of_two_swapped_events {E : Type u} (R : E → E)
    (zero one a b : E) (az : a ≠ zero) (ao : a ≠ one) (ab : a ≠ b)
    (ra : R a = b) (rb : R b = a)
    (fixed : ∀ x, R (R x) = x → x = zero ∨ x = one ∨ x = a ∨ x = b) :
    ¬ ∃ S : E → E, Function.Injective S ∧ S zero = zero ∧ S one = one ∧
      (∀ x, S (S x) = R x) := by
  intro h
  obtain ⟨S, inj, sz, so, sq⟩ := h
  have comm := square_commutes sq
  have fa : R (R (S a)) = S a := calc
    R (R (S a)) = R (S (R a)) := congrArg R (comm a).symm
    _ = S (R (R a)) := (comm (R a)).symm
    _ = S a := by rw [ra, rb]
  rcases fixed (S a) fa with h | h | h | h
  · exact az (inj (h.trans sz.symm))
  · exact ao (inj (h.trans so.symm))
  · have hh := sq a
    rw [h, h, ra] at hh
    exact ab hh
  · have sb : S b = a := by
      have c := comm a
      rw [ra, h, rb] at c
      exact c
    have hh := sq a
    rw [h, sb, ra] at hh
    exact ab hh

end IUAppendixA21TowerAlgebra
