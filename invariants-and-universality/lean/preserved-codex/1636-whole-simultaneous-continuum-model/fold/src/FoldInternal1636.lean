import FoldAdjust1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}
variable {R' : Presentation V B'.H.carrier} {u : V.obj → Point B'.H}
variable {c' : Cover Q' Z A} {op' : Operator B'}

theorem eventD {a : 𝒳 → V.obj} {p : 𝒳 → V.obj → Prop}
    (d : DP (bindC (bindC 𝒞)) (fun z => p z.1.1 z.2))
    (b : DF 𝒞 a) (Z : V.obj) : DP 𝒞 (fun z => Event V Z (a z) (p z)) := by
  apply DP.some
  apply DP.both (DP.mem (DF.here _) b.up)
  apply DP.every
  exact (DP.mem (DF.here _) (DF.const _ Z)).imp ((DP.mem (DF.here _) DF.here1).iff d)

theorem signalD {a : 𝒳 → V.obj → V.obj} (Z A K : V.obj)
    (h : DF (bindC (bindC (bindC 𝒞))) (fun z => a z.1.1.1 z.2)) :
    DP 𝒞 (fun z => Signal V Z A K (a z)) := by
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) (DF.const _ K))
  exact eventD (𝒞:=bindC 𝒞) (p:=fun z t => V.mem z.2 (a z.1 t))
    (DP.mem DF.here2 h) (DF.const _ A) Z

variable (op' : Operator B') (c' : Cover Q' Z A)

def valueAt (u : V.obj → Point B'.H) (E t : V.obj) :=
  op'.val (partialSum c' B' E t (u t))

theorem valueD (d : InternalFn V (fun t => (u t).v))
    {a b : 𝒳 → V.obj} (p : DF 𝒞 a) (q : DF 𝒞 b) :
    DG 𝒞 (fun z => valueAt op' c' u (a z) (b z)) :=
  op'.df (partialD _ _ p q (v:=fun z => u (b z)) (d q))

theorem measurableD (P'' : Presentation V G.carrier) (d : InternalFn V (fun t => (u t).v)) :
    Predicate V (fun E => Signal V Z A P''.K (fun t => P''.put (valueAt op' c' u E t).v)) :=
  signalD _ _ _ (P''.encode (valueD op' c' (u:=u) d (DF.input V).up.up.up (DF.here _)).val)
end Fold
end Interval
end IU1636.Relative
