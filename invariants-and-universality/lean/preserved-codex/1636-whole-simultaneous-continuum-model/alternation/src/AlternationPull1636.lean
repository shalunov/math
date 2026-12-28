import AlternationRealize1636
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
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

abbrev pull (G' : GroupCode V) (f J x : V.obj) := Point.read G' (V.ev J (V.ev f x))

variable {s : Letters G} {G' : GroupCode V} {r t : Seq G} {u' v' : Point G'}

structure Includes (_g : Guest s K E A X Y f I μ) (G' : GroupCode V) (J : V.obj) : Prop where
  map : V.Map J Y G'.carrier
  inj : V.InjOn J Y

namespace Includes
variable {g : Guest s K E A X Y f I μ} (w' : Includes g G' J)
include w'
theorem value (a : V.mem x X) : (pull G' f J x).v = V.app J (V.ev f x) :=
  (Derivation.pointRead (ev_mem w'.map (ev_mem g.image.map a))).trans (ev_map w'.map (ev_mem g.image.map a))

theorem step (a : V.mem x X) (b : V.mem y X) (l : V.mem k K) (d : Represents V Y M (law V f I μ k)) :
    (pull G' f J (rows V μ k x y)).v =
      V.app J (V.productAt M (V.ev f x) (V.ev f y)) := by
  rw [w'.value (g.part.closed _ l a b),g.image.hom l a b,
    d.same (ev_mem g.image.map a) (ev_mem g.image.map b)]

theorem hom (l : V.mem k K) (d : Represents V Y M (law V f I μ k))
    (h : ∀ x y, V.mem x Y → V.mem y Y → V.app J (V.productAt M x y) = G'.prod (V.app J x) (V.app J y))
    (x y) (a : V.mem x X) (b : V.mem y X) :
    pull G' f J (rows V μ k x y) = pull G' f J x * pull G' f J y := by
  apply Point.ext
  change _ = G'.prod _ _
  rw [w'.step a b l d,w'.value a,w'.value b,h _ _ (ev_mem g.image.map a) (ev_mem g.image.map b)]

theorem read (p : ∀ x y, V.mem x X → V.mem y X →
    pull G' f J (rows V μ k x y) = pull G' f J x * pull G' f J y)
    (l : V.mem k K) (d : ∀ x y : Point G, μ k x.v y.v = (x*y).v) :
    Reading s X (pull G' f J) := by
  have e : ∀ i, V.mem i (coords V) → seen G (neutral G) i = (1 : Point G) :=
    fun _ t => (congrArg (Point.read G) (silent_at G.unit_mem t)).trans (Point.read_v 1)
  have u : Realizes s X (pull G' f J) 1 (pull G' f J (neutral G)) :=
    ⟨_,g.part.zero,rfl,fun _ h => corners e h⟩
  have t (x y) (a : V.mem x X) (b : V.mem y X) :
      pull G' f J x = pull G' f J y ↔ Related s x y := by
    rw [←g.classes.kernel a b]
    refine ⟨fun m => w'.inj _ _ (ev_mem g.image.map a) (ev_mem g.image.map b) ?_,
      fun l => congrArg (fun z => Point.read G' (V.ev J z)) l⟩
    rw [←w'.value a,←w'.value b,m]
  refine ⟨?_,fun _ _ => t _ _,?_⟩
  · intro _ _ _ b
    exact (DG.read ((DF.const _ J).ev ((DF.const _ f).ev b))).val
  have v := u.act u g.part l (w:=(· * ·)) d (op:=(· * ·)) p
  obtain ⟨x,a,r,b⟩ := v.witness
  obtain ⟨y,c,m,n⟩ := u.witness
  have z := (t _ _ a c).mpr (Eqn.of_eq s (fun i hi => by
    rw [b i hi,n i hi]
    change (1 : Quad G) * 1 = 1
    rw [one_mul]))
  rw [r,m] at z
  have t' := mul_left_cancel (z.trans (mul_one _).symm)
  exact t' ▸ u
end Includes

end Alternation
end Interval
end IU1636.Relative
