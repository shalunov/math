import BalancePlane1636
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

variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}

theorem seenDG {S i : 𝒳 → V.obj} (s : DF 𝒞 S) (u : DF 𝒞 i) :
    DG 𝒞 (fun x => seen G (S x) (i x)) := DG.read (s.ev u)

theorem sumDP (c : Plane G) {u : 𝒳 → V.obj → Point G}
    (d : DG (bindC (bindC (bindC (bindC 𝒞)))) (fun x => u x.1.1.1.1 x.2)) :
    DP 𝒞 (fun z => Sum c.C (u z) 1) := by
  unfold Sum Trace Tail
  apply DP.some
  apply DP.both
  · exact IU16410.DP.eqG (seenDG (DF.here _) (DF.const _ _)) (DG.const _ _)
  apply DP.both
  · exact IU16410.DP.eqG (seenDG (DF.here _) (DF.const _ _)) (DG.const _ _)
  apply DP.every
  apply DP.imp
  · cells1634
  apply DP.both
  · exact c.defn (seenDG (DF.here _).up (DF.here _))
  apply DP.imp
  · exact (DP.eq (DF.here _) (DF.const _ _)).neg
  apply DP.some
  apply DP.both
  · cells1634
  apply DP.every
  apply DP.imp
  · cells1634
  apply DP.imp
  · cells1634
  exact IU16410.DP.eqG (seenDG (DF.here _).up.up.up (DF.here _).up.up)
    ((seenDG (DF.here _).up.up.up (DF.here _)).mul d)

theorem Plane.subtract (c : Plane G) (a : c.In α) (b : c.In β) (u : Sum c.C α p')
    (v : Sum c.C β p') : Sum c.C (fun i => α i * (β i)⁻¹) 1 := by
  have r := c.sums a u (c.negative b v)
  rw [mul_inv_cancel] at r
  exact r

theorem Plane.diff (c : Plane G) (a : V.mem i V.omegaTwo) (b : V.mem j V.omegaTwo)
    (p : c.C p') : Sum c.C (fun k => spike i p' k * (spike j p' k)⁻¹) 1 := by
  refine c.subtract ?_ ?_ (single a c.unit p) (single b c.unit p)
  all_goals intro _ _; unfold spike; split <;> first | exact p | exact c.unit

theorem detect {C : Point G → Prop} (u : C 1) (p : C p') (ne : p' ≠ 1)
    (a : V.mem i V.omegaTwo) : ¬Sum C (spike i p') 1 :=
  fun h => ne (unique (single a u p) h)

end Balance
end Interval
end IU1636.Relative
