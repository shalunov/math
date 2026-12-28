import BalanceCubic1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

namespace Cubic
variable (c : Cubic G) {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {f : 𝒳 → Point G}

theorem centralDP (a : DG 𝒞 f) : DP 𝒞 (fun x => c.Central (f x)) :=
  IU16410.DP.allG (IU16410.DP.eqG (c.df a.up (DG.read (DF.here _))) (DG.const _ 1))

theorem secondDP (a : DG 𝒞 f) : DP 𝒞 (fun x => c.Second (f x)) :=
  IU16410.DP.allG (c.centralDP (c.df a.up (DG.read (DF.here _))))

theorem layerDP (a : DG 𝒞 f) : DP 𝒞 (fun x => c.Layer (f x)) :=
  (c.secondDP a).both (IU16410.DP.allG ((c.secondDP (DG.read (DF.here _))).imp
    (IU16410.DP.eqG (c.df a.up (DG.read (DF.here _))) (DG.const _ 1))))

def plane : Plane G :=
  ⟨c.Layer,c.layerDP,c.central c.z_unit,fun _ _ => c.add,fun _ => c.inverse,fun _ _ => c.exchange⟩

theorem contract (a : c.plane.In α) (s : Sum c.Layer α 1) (x : Point G) :
    Sum c.Layer (fun i => c.br (α i) x) 1 := by
  have u := c.plane.image (f:=fun y => c.br y x)
    (fun d => c.df d (DG.const _ _)) (c.zero x) (fun _ _ => c.pair _ _)
    (fun y _ _ h => c.product y h.1 x) a s
  rw [c.zero] at u
  exact u
end Cubic

end Balance
end Interval
end IU1636.Relative
