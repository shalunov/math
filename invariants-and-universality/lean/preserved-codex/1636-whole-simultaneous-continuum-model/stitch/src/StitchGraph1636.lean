import StitchPairs1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

variable {s : Cosets.Layer G} {t : Cosets.Layer H}

def Rev (R : Point G → Point H → Prop) (u : Point H) (x : Point G) := R x u

theorem revD (d : Formula R') : Formula (Rev R') := fun a b => d b a

theorem closure_rev (d : Formula F') (b : Formula S') :
    Below (Rev (Closure F' S')) (Closure (Rev F') (Rev S')) :=
  fun _ _ a => Closure.le (revD (Closure.formula (revD d) (revD b))) (Closure.plane _ _).flip
    (fun _ _ e => Closure.base e) (fun _ _ e => Closure.seed e) _ _ a

theorem domain (d : Formula R') (p : Plane R') : Cyclic.Group (Defined R') := by
  refine ⟨?_,⟨1,p.1⟩,?_,?_⟩
  · intro _ _ _ a
    apply IU16410.DP.exG
    exact d a.up (DG.read (DF.here _))
  · rintro x z ⟨y,a⟩ ⟨w,b⟩
    exact ⟨_,p.2.1 _ _ _ _ a b⟩
  rintro x ⟨y,a⟩
  exact ⟨_,p.2.2 _ _ a⟩

structure Along (s : Cosets.Layer G) (t : Cosets.Layer H)
    (P : Point G → Prop) (R : Point G → Point H → Prop) : Prop where
  formula : Formula R
  plane : Plane R
  single : Single R
  inj : Single (Rev R)
  covers : Included P (Defined R)
  product : Matched s t R R R

structure Match (s : Cosets.Layer G) (t : Cosets.Layer H)
    (F S : Point G → Point H → Prop) : Prop where
  base : Formula F
  plane : Plane F
  single : Single F
  inj : Single (Rev F)
  central : CentralPairs s t F
  formula : Formula S
  comm : Compatible F S
  pair : Matched s t F S S
  independent : Separate s.K S
  other : Separate t.K (Rev S)
  powers : Powers s.K F S
  back : Powers t.K (Rev F) (Rev S)

theorem Match.rev (m : Match s t F' S') : Match t s (Rev F') (Rev S') :=
  ⟨revD m.base,m.plane.flip,m.inj,m.single,fun _ _ r => (m.central _ _ r).symm,revD m.formula,
    fun _ _ _ _ a b => m.comm _ _ _ _ a b,fun _ _ _ _ a b => m.pair _ _ _ _ a b,
    m.other,m.independent,m.back,m.powers⟩

theorem Match.function (m : Match s t F' S') : Single (Closure F' S') :=
  complete m.base m.plane m.single m.formula (comms m.base m.plane m.central m.comm)
    (meetings s.central.sub.1 m.formula (fun _ _ h => (m.central _ _ h).1) m.independent m.powers)

theorem Match.along (m : Match s t F' S') (a : Stage s.K C' B')
    (b : Included s.K (Defined F')) (e : Included B' (Defined S')) :
    Along s t C' (Closure F' S') := by
  have f : Formula (Closure F' S') := Closure.formula m.base m.formula
  have p := Closure.plane F' S'
  refine ⟨f,p,m.function,fun _ h => m.rev.function _ (closure_rev m.base m.formula _ _ h),?_,
    fun _ _ _ _ u v => Closure.base (pairs m.base m.plane m.central m.pair _ _ _ _ u v)⟩
  intro x c
  refine hull_le (domain f p) ?_ x (a.whole _ c)
  rintro z (u|v)
  · obtain ⟨w,h⟩ := b z u
    exact ⟨_,Closure.base h⟩
  obtain ⟨w,h⟩ := e z v
  exact ⟨_,Closure.seed h⟩
end Stitch
end Interval
end IU1636.Relative
