import NamedEntry1639

/-! From an equality-preserving map into a Boolean presentation to actual
embeddings. Operations are tested on every subcondition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

variable {G H : Type u} [Group G] [Group H]

def fib (U : Roster κ B H) (p : B) : Fiber κ B :=
  ⟨U.A,p,le_top.trans U.group.ge,⟨toOrdinalSlots ((mk_le_of_surjective U.onto).trans_eq
    (mk_ord_toType _)) 1⟩⟩

def pt (U : Roster κ B H) (p : B) (a : H) : (fib U p).Point where
  val i := p ⊓ U.atLabel a i
  typed _ := inf_le_right.trans inf_le_left
  small _ := inf_le_left
  cover := by rw [← inf_iSup_eq,U.cover,inf_top_eq];exact le_rfl
  single _ _ := U.point (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

theorem pt_iff (U : Roster κ B H) (hp : q ≤ p) (a b : H) :
    q ≤ (fib U p).equal (pt U p a) (pt U p b) ↔ q ≤ U.D.eq a b := by
  constructor
  · intro he
    refine (pt U p a).decide hp fun i r hr hi => ?_
    have hb := (fib U p).transports (hr.trans he) hi
    exact U.step (hi.trans (inf_le_right.trans inf_le_right))
      (U.back (hb.trans (inf_le_right.trans inf_le_right)))
  · intro he
    refine le_iInf fun i => over fun r hr hi => ?_
    exact le_inf (hr.trans hp) (le_inf (hi.trans (inf_le_right.trans inf_le_left))
      (U.step (U.back (hr.trans he)) (hi.trans (inf_le_right.trans inf_le_right))))

theorem pt_mul (U : Roster κ B H) (p : B) (a b : H) :
    pt U p (a*b) = pt U p a * pt U p b := by
  refine Fiber.Point.ext fun i => ?_
  have hp := (pt U p (a*b)).small i
  refine (pt U p a).decide hp fun j s hs hj =>
    (pt U p b).decide (hs.trans hp) fun k r hr hk => ?_
  exact (fib U p).evaluate (hr.trans hj) hk (U.product (hr.trans (hj.trans inf_le_right))
    (hk.trans inf_le_right) ((hr.trans hs).trans inf_le_right))

def pointHom (U : Roster κ B H) (p : B) : H →* (fib U p).Point :=
  MonoidHom.mk' (pt U p) (pt_mul U p)

structure Realizes (D : EqValue B G) (T : EqValue B H) (p : B) (f : G → H) : Prop where
  mul : ∀ x y, p ≤ T.eq (f (x*y)) (f x * f y)
  localEq : ∀ x y, ∀ q ≤ p, q ≤ D.eq x y ↔ q ≤ T.eq (f x) (f y)

theorem Realizes.arrow {K : Fiber κ B} {T : EqValue B H} {f : K.Point → H}
    (h : Realizes K.congruence T K.p f) (hH : #H ≤ κ) :
    ∃ F, K.p ≤ arrowTest K.A (Roster.make T hH).A F := by
  let U := Roster.make T hH
  let L := fib U K.p
  have hm (x y : K.Point) :
      pt U K.p (f (x*y)) = pt U K.p (f x) * pt U K.p (f y) := by
    rw [← pt_mul]
    exact (L.eq_iff _ _).mp ((pt_iff U le_rfl _ _).mpr (h.mul x y))
  let g := MonoidHom.mk' (fun x => pt U K.p (f x)) hm
  exact Fiber.realize_map (L := L) rfl g (fun x y _ hq =>
    (h.localEq x y _ hq).trans (pt_iff U hq _ _).symm)

theorem value_of_local (K : Fiber κ B) (L : Fiber κ B) (f : K.Point →* L.Point)
    (h : Fiber.Local f) : Realizes K.congruence L.congruence K.p f :=
  ⟨fun x y => by rw [map_mul];exact L.identical _,h⟩

end IU1639.NamedGroup.Middle
