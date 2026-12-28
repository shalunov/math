import IU1077RotationLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G E : Type} [Group G] [Group E] {K : ℕ}

open Alphabet
variable {W : Alphabet G} {w : G} {n : ℕ}

/-- Pull the geometry back along the central extension. The large
displacement axiom holds upstairs because each lifted cyclic subgroup
maps injectively to its image. -/
def upstairs_spin (F : Rotation W w n) (π : E →* G) (onto : Surjective π)
    (cent : π.ker ≤ Subgroup.center E) {r : E} (eq : π r = w^n) : Spin E 0 where
  d a x y := F.S.d (π a) (π x) (π y)
  e := F.S.e
  R := wheel r 1
  zero _ _ := F.S.zero ..
  sym _ _ _ := F.S.sym ..
  tri _ _ _ _ := F.S.tri ..
  move := wheel_left r 1
  left g a x y := by rw [map_mul,map_mul,map_mul]; exact F.S.left ..
  turn := by
    intro a v hv x y
    rw [map_mul,map_mul]
    exact F.S.turn (wheel_over F π eq hv).1 _ _
  large := by
    intro a v hv e x
    obtain ⟨h,k⟩ := wheel_over F π eq hv
    rw [map_mul]
    exact F.S.large h (mt k e) _
  apart := by
    intro a b h x
    exact F.S.apart (mt (same_wheel F π onto cent eq) h) _
  thin := by
    intro a b v ne h
    rw [map_mul]
    exact F.S.thin (mt (same_wheel F π onto cent eq) ne) (wheel_over F π eq h).1

variable (F : Rotation W w n) (π : E →* G) (onto : Surjective π)
    (cent : π.ker ≤ Subgroup.center E) {r : E} (eq : π r = w^n)

include F eq onto cent
/-- In an arbitrary central extension, the normal closure of any
lift of the filling word intersects the old central kernel trivially. -/
theorem lift_independent {x : E} (hx : x ∈ normalClosure ({r} : Set E)) (e : π x = 1) :
    x = 1 := by
  let S := upstairs_spin F π onto cent eq
  have h : r ∈ S.R 1 := by
    change r ∈ wheel r 1 1
    rw [wheel,map_one,pow_one]
    exact mem_zpowers _
  refine S.projection_faithful π W onto ?_ ?_ h hx e
  · intro a y z t
    change F.S.d _ _ (π (y*z)) ≤ F.S.e
    rw [map_mul]
    exact F.local_bound _ _ _ t
  intro a y z t
  change F.S.d _ (π y) (π z) = 0
  rw [t,F.S.zero]

end
end IU1077.Spin
