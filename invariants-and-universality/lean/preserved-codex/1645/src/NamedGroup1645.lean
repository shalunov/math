import Normalize1645

/-! A group on canonical ordinal names. Evaluation of group words
is compatible with decoding on every Boolean condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Set Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B D X I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

namespace Eval
variable (e : Eval B D) [Group X] {p : B} {x y z t : D → X}

theorem mul (hx : p ≤ e.eqv x z) (hy : p ≤ e.eqv y t) : p ≤ e.eqv (x*y) (z*t) :=
  (le_inf hx hy).trans ((e.meet _ _).trans (e.mono fun d h =>
    congrArg₂ (· * ·) (show x d = z d from h.1) (show y d = t d from h.2)))

theorem inv (hx : p ≤ e.eqv x z) : p ≤ e.eqv x⁻¹ z⁻¹ :=
  hx.trans (e.mono fun d h => congrArg Inv.inv (show x d = z d from h))

end Eval

namespace Palette
variable (c : Palette B D X κ) [Group X]

structure Closed : Prop where
  one : c.covered (1 : D → X)
  inv : ∀ {x}, c.covered x → c.covered x⁻¹
  mul : ∀ {x y}, c.covered x → c.covered y → c.covered (x*y)

theorem closedOf (one : ∃ i, (1 : D → X) = c.rep i)
    (inv : ∀ i, ∃ j, (c.rep i)⁻¹ = c.rep j)
    (mul : ∀ i j, ∃ k, (c.rep i) * (c.rep j) = c.rep k) : c.Closed := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := one
    exact hi.symm ▸ c.hasRep i
  · intro x hx
    refine c.closure (I := ULift.{u} Unit) (fun v => (v ⟨()⟩)⁻¹)
      (fun u => inv _) (x := fun _ => x) (fun _ => hx)
  · intro x y hx hy
    refine c.closure (I := ULift.{u} Bool) (fun v => v ⟨true⟩ * v ⟨false⟩)
      (fun u => mul _ _) (x := fun i => if i.down then x else y) ?_
    intro i
    split <;> assumption

def group : GroupName B κ where
  carrier x := x.agree (c.encode (c.decode x))
  unit := c.encode 1
  inv x := c.encode (c.decode x)⁻¹
  mul x y := c.encode (c.decode x * c.decode y)

variable {q : B} {x y : Val B κ} {s t : D → X}

structure Track (q : B) (x : Val B κ) (s : D → X) : Prop where
  mem : c.group.has q x
  eq : q ≤ c.v.eqv (c.decode x) s

theorem track (hx : c.group.has q x) : c.Track q x (c.decode x) := ⟨hx,c.v.refl _⟩

theorem encoded (hs : c.covered s) : c.Track q (c.encode s) s :=
  ⟨c.enc hs (c.hasDecode _) (c.v.rev (c.decoded hs)),c.decoded hs⟩

theorem ext (hx : c.group.has q x) (he : q ≤ x.agree y) : c.group.has q y :=
  Test.trans (he.trans_eq (Index.agree_symm _ _)) (Test.trans hx
    (c.enc (c.hasDecode _) (c.hasDecode _) (he.trans (c.decode_congr _ _))))

variable {c}

theorem Track.le (hx : c.Track q x s) (hy : c.Track q y t)
    (he : q ≤ c.v.eqv s t) : q ≤ x.agree y :=
  Test.trans hx.mem (Test.trans (c.enc (c.hasDecode x) (c.hasDecode y)
    (c.v.trans hx.eq (c.v.trans he (c.v.rev hy.eq))))
      (hy.mem.trans_eq (Index.agree_symm _ _)))

theorem Track.same (hx : c.Track q x s) (hy : c.Track q y t)
    (he : ∀ d, s d = t d) : q ≤ x.agree y := hx.le hy (c.v.all he)

theorem Track.cut (hx : c.Track q x s) (hy : c.Track q y t) :
    q ⊓ c.v.eqv s t ≤ x.agree y :=
  Track.le (q := q ⊓ c.v.eqv s t) (c := c)
    ⟨inf_le_left.trans hx.mem,inf_le_left.trans hx.eq⟩
    ⟨inf_le_left.trans hy.mem,inf_le_left.trans hy.eq⟩ inf_le_right

theorem Track.mul (hx : c.Track q x s) (hy : c.Track q y t) (h : c.Closed) :
    c.Track q (c.group.mul x y) (s*t) :=
  let m := c.encoded (q := q) (h.mul (c.hasDecode x) (c.hasDecode y))
  ⟨m.mem,c.v.trans m.eq (c.v.mul hx.eq hy.eq)⟩

theorem Track.inv (hx : c.Track q x s) (h : c.Closed) :
    c.Track q (c.group.inv x) s⁻¹ :=
  let m := c.encoded (q := q) (h.inv (c.hasDecode x))
  ⟨m.mem,c.v.trans m.eq (c.v.inv hx.eq)⟩

variable (h : c.Closed)
include h

theorem Closed.unit : c.Track q c.group.unit 1 := c.encoded h.one

theorem Closed.laws : c.group.Laws ⊤ where
  ext _ _ _ _ := c.ext
  unit_mem := h.unit.mem
  inv_mem _ _ _ hx := ((c.track hx).inv h).mem
  mul_mem _ _ _ _ hx hy := ((c.track hx).mul (c.track hy) h).mem
  inv_congr _ _ x y _ he := c.enc (h.inv (c.hasDecode x)) (h.inv (c.hasDecode y))
    (c.v.inv (he.trans (c.decode_congr _ _)))
  mul_congr _ _ x y z t _ _ he hg :=
    c.enc (h.mul (c.hasDecode x) (c.hasDecode y)) (h.mul (c.hasDecode z) (c.hasDecode t))
      (c.v.mul (he.trans (c.decode_congr _ _)) (hg.trans (c.decode_congr _ _)))
  assoc := by
    intro r _ _ _ _ hx hy hz
    exact (((c.track hx).mul (c.track hy) h).mul (c.track hz) h).same
      ((c.track hx).mul ((c.track hy).mul (c.track hz) h) h) (fun _ => mul_assoc _ _ _)
  left _ _ _ hx := (h.unit.mul (c.track hx) h).same (c.track hx) (fun _ => one_mul _)
  right _ _ _ hx := ((c.track hx).mul h.unit h).same (c.track hx) (fun _ => mul_one _)
  inverse _ _ _ hx := (((c.track hx).inv h).mul (c.track hx) h).same h.unit
    (fun _ => inv_mul_cancel _)

end Palette
end IU1645
end
#print axioms IU1645.Palette.Closed.laws
