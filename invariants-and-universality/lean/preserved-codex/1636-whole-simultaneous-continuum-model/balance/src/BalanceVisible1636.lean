import BalanceNull1636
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

structure DQ {𝒳 : Type} (𝒞 : V.Ctx 𝒳) (r : 𝒳 → Quad G) : Prop where
  x : DG 𝒞 (fun a => (r a).x)
  y : DG 𝒞 (fun a => (r a).y)
  u : DG 𝒞 (fun a => (r a).u)
  v : DG 𝒞 (fun a => (r a).v)

namespace DQ
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {r t : 𝒳 → Quad G}
theorem mul (a : DQ 𝒞 r) (b : DQ 𝒞 t) : DQ 𝒞 (fun i => r i * t i) :=
  ⟨a.x.mul b.x,a.y.mul b.y,a.u.mul b.u,a.v.mul b.v⟩
theorem inv (a : DQ 𝒞 r) : DQ 𝒞 (fun i => (r i)⁻¹) := ⟨a.x.inv,a.y.inv,a.u.inv,a.v.inv⟩
theorem total (a : DQ 𝒞 r) : DG 𝒞 (fun i => (r i).total) :=
  (a.x.mul a.u.inv).mul (a.y.mul a.v.inv)
theorem act (c : Cubic G) (a : DQ 𝒞 r) (b : DQ 𝒞 t) :
    DQ 𝒞 (fun i => Quad.act c (r i) (t i)) :=
  ⟨c.df a.x b.x,c.df a.y b.y,c.df a.u b.u,c.df a.v b.v⟩
theorem fit (s : Letters G) (h : DQ 𝒞 r) : DP 𝒞 (fun i => Quad.Fit s (r i)) := by
  have l := DG.const 𝒞 (1 : Point G)
  have a := DG.const 𝒞 s.a
  have b := DG.const 𝒞 s.b
  have c := DG.const 𝒞 s.c
  unfold Quad.Fit
  open IU16410.DP in
    exact (s.layerDP h.x).both ((s.layerDP h.y).both ((s.layerDP h.u).both ((s.layerDP h.v).both
      ((eqG (s.df h.u b) l).both ((eqG (s.df h.u c) l).both ((eqG (s.df h.v b) l).both
        ((eqG (s.df h.v c) l).both ((eqG (s.df h.x a) (s.df h.u a)).both
          ((eqG (s.df h.u a) (s.df h.v a)).both (allG (eqG
            (s.df h.y.up (DG.read (DF.here _))) (s.df h.v.up (DG.read (DF.here _))))))))))))))
end DQ

variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {r : 𝒳 → Seq G}
theorem nullDP (s : Letters G)
    (p : DQ (bindC 𝒞) (fun i => r i.1 i.2))
    (q : DQ (bindC (bindC (bindC (bindC 𝒞)))) (fun i => r i.1.1.1.1 i.2)) :
    DP 𝒞 (fun i => Null s (r i)) :=
  (DP.every ((DP.mem (DF.here _) (DF.const _ V.omegaTwo)).imp (p.fit s))).both
    (sumDP s.plane q.total)

end Balance
end Interval
end IU1636.Relative
