import ProfilesBounds1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Profiles
open IU16410 (Sets GroupCode Point DG)
open scoped Classical commutatorElement
open Cyclic Cosets Exponents Stitch
open Records (Operator Internal)
open Labelled (Tags Decoder tags_low)
variable {G H D' Z' : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {x' y' z' : Point G} {a' b' : Point H} {i' j' : V.N}
variable {s' : Cosets.Layer G} {t' : Cosets.Layer H}
variable {c' : Character s'.K D'} {d' : Character t'.K D'}
variable {δ : V.obj → V.obj → V.obj}
variable {N' : GroupCode V} {s'' : Cosets.Layer Z'} {d'' : Character s''.K D'}
variable {m' : SortKind}
namespace Cut
variable {B' : Point H → Prop} (r' : Restriction B' Z') (low : Included t'.K B')

theorem comm (x y : Point Z') : r'.val ⁅x,y⁆ = ⁅r'.val x,r'.val y⁆ := by
  simp only [commutatorElement_def,r'.times,r'.toArrow.inverse]

def bracket (t : Cosets.Layer H) (x y : Point Z') :=
  Point.read Z' (t.br (r'.val x) (r'.val y)).v

include low in
theorem prod (x y) : r'.val (bracket r' t' x y) = t'.br (r'.val x) (r'.val y) :=
  r'.back (low _ (t'.range _ _))

def layer (low : Included t'.K B') : Cosets.Layer Z' where
  K x := t'.K (r'.val x)
  central := by
    refine ⟨Cosets.Arrow.pull r'.toArrow t'.central.sub,?_,?_⟩
    · intro x h y
      apply r'.inj
      rw [r'.times,r'.times,t'.central.center _ h]
    intro x y
    rw [comm]
    exact t'.central.small _ _
  br := bracket r' t'
  df := fun a b => DG.read (t'.df (r'.df a) (r'.df b)).val
  left := by
    intro x y z
    apply r'.inj
    rw [prod r' low,r'.times,r'.times,prod r' low,prod r' low,t'.left]
  right := by
    intro x y z
    apply r'.inj
    rw [prod r' low,r'.times,r'.times,prod r' low,prod r' low,t'.right]
  range := by
    intro x y
    rw [prod r' low]
    exact t'.range _ _
  kill := by
    intro x k y
    constructor
    · apply r'.inj
      rw [prod r' low,r'.toArrow.one,(t'.kill _ k _).1]
    apply r'.inj
    rw [prod r' low,r'.toArrow.one,(t'.kill _ k _).2]

def character (low : Included t'.K B') (d : Character t'.K D') : Character (layer r' low).K D' where
  val x := d.val (r'.val x)
  df := fun a => d.df (r'.df a)
  times := by
    intro x y a b
    rw [r'.times,d.times _ _ a b]

theorem faithful (h : Faithful d') : Faithful (character r' low d') :=
  fun _ _ a b e => r'.inj (h _ _ a b e)

theorem legal (h : m'.Legal t') : m'.Legal (layer r' low) := by
  cases m'
  · intro x y
    exact r'.inj ((prod r' low x y).trans ((h _ _).trans (comm r' x y).symm))
  intro x y
  apply r'.inj
  rw [r'.times,r'.times,h]
end Cut
end Profiles
end Interval
end IU1636.Relative
