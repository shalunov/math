import RecordsProduct1636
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
namespace Records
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
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion
variable {c' : Character s'.K D'} {u' : Coding s' c' X}

namespace Bundle
variable (C : Bundle V m' I)
abbrev get (x : Point C.H) (i : V.obj) := V.ev x.v i
theorem mem (a : V.mem i I) (x : Point C.H) : V.mem (C.get x i) (Xs V i) :=
  C.domain.atSlot x.mem a
theorem ext {x y : Point C.H} (h : ∀ i, V.mem i I → C.get x i = C.get y i) : x=y :=
  Point.ext (C.domain.ext x.mem y.mem h)
theorem one (a : V.mem i I) : C.get 1 i = O V i := C.unit _ a
theorem prod (a : V.mem i I) (x y : Point C.H) :
    C.get (x*y) i = plus V m' i (C.get x i) (C.get y i) := C.times _ a x y
theorem neg (a : V.mem i I) (x : Point C.H) :
    C.get x⁻¹ i = inv V m' i (C.get x i) := C.inverse _ a x
theorem comm (a : V.mem i I) (x y : Point C.H) :
    C.get ⁅x,y⁆ i = com V m' i (C.get x i) (C.get y i) := by
  simp only [commutatorElement_def,C.prod a,C.neg a,com]
def zone (x : Point C.H) := ∀ i, V.mem i I → region V (C.get x i)
def product (x y : Point C.H) : Point C.H :=
  ⟨combine V I (br V m') x.v y.v,C.domain.build (col (brDF V m') x.v y.v)
    (fun i a => ((C.tables i a).2.1 _ _ (C.mem a x) (C.mem a y)).2.2.1)⟩
theorem atProd (a : V.mem i I) (x y : Point C.H) :
    C.get (C.product x y) i = br V m' i (C.get x i) (C.get y i) :=
  combine_at (brDF V m') a x.v y.v

variable (witness : ∀ i, V.mem i I → CentralTest V m' i)
include witness
theorem central : Central C.zone := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro _ _ x d
    apply DP.every
    exact (DP.mem (DF.here _) (DF.const _ _)).imp
      (DP.eq (fieldDF _ false (d.up.val.ev (DF.here _))) (DF.const _ _))
  · intro i e
    rw [C.one e]
    exact (witness _ e).1
  · intro x y a b i e
    rw [C.prod e]
    exact ((witness i e).2 _ _ (C.mem e x) (C.mem e y)).2.2 (a _ e) |>.2.2.2.2 (b _ e)
  · intro x a i e
    rw [C.neg e]
    exact (((witness i e).2 _ _ (C.mem e x) (C.mem e x)).2.2 (a _ e)).1
  · intro x a y
    apply C.ext
    intro i e
    rw [C.prod e,C.prod e]
    exact (((witness i e).2 _ _ (C.mem e x) (C.mem e y)).2.2 (a _ e)).2.1
  intro x y i e
  rw [C.comm e]
  exact ((witness i e).2 _ _ (C.mem e x) (C.mem e y)).2.1
end Bundle
end Records
end Interval
end IU1636.Relative
