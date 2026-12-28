import ConjugationExclusion1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

abbrev prod (G : GroupCode V) := powerOp V (grid V) (operation G V.empty)
abbrev inv (G : GroupCode V) (x : V.obj) := powerOp V (grid V) (operation G V.one) x x

structure Part (G : GroupCode V) (Y : V.obj) : Prop where
  inside : ∀ x, V.mem x Y → V.Map x (grid V) G.carrier
  unit : V.mem (silent V (grid V) G.id) Y
  closure : Equations.Closed V V.two Y (Expansion.powers V (grid V) (operation G))

namespace Part
variable {G : GroupCode V}

theorem pm (s : Part G Y) : OnSet V Y (prod G) := s.closure _ (two_tags V).1
theorem im (s : Part G Y) (hx : V.mem x Y) : V.mem (inv G x) Y := s.closure _ (two_tags V).2.1 hx hx

def pt (s : Part G Y) {i x} (t : V.mem i (grid V)) (m : V.mem x Y) : Point G :=
  ⟨V.ev x i,ev_mem (s.inside _ m) t⟩

theorem pt_prod (s : Part G Y) (t : V.mem i (grid V)) (a : V.mem x Y) (b : V.mem y Y) :
    s.pt t (s.pm a b) = s.pt t a * s.pt t b := by
  apply Point.ext
  exact (powerVal (Expansion.binary (ternary G) _) (closed G _ (two_tags V).1)
    (s.inside _ a) (s.inside _ b) t).trans (productAt G (s.pt t a).mem (s.pt t b).mem)

theorem pt_inv (s : Part G Y) (t : V.mem i (grid V)) (a : V.mem x Y) :
    s.pt t (s.im a) = (s.pt t a)⁻¹ := by
  apply Point.ext
  exact (powerVal (Expansion.binary (ternary G) _) (closed G _ (two_tags V).2.1)
    (s.inside _ a) (s.inside _ a) t).trans (inverseAt G (s.pt t a).mem _)

theorem pt_unit (s : Part G Y) (t : V.mem i (grid V)) : s.pt t s.unit = 1 :=
  Point.ext (silent_at G.unit_mem t)

theorem by_point (s : Part G Y) (a : V.mem x Y) (b : V.mem y Y)
    (h : ∀ i, ∀ t : V.mem i (grid V), s.pt t a = s.pt t b) : x = y :=
  ev_ext (s.inside _ a) (s.inside _ b) (fun i t => congrArg Point.v (h i t))

theorem assoc (s : Part G Y) : Assoc V Y (prod G) := by
  intro x y z a b c
  apply s.by_point (s.pm (s.pm a b) c) (s.pm a (s.pm b c))
  intro i t
  rw [s.pt_prod t (s.pm a b) c,s.pt_prod t a b,s.pt_prod t a (s.pm b c),s.pt_prod t b c,mul_assoc]

end Part

end Conjugation
end Interval
end IU1636.Relative
