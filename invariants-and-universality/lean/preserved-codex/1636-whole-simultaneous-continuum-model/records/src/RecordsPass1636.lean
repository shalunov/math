import RecordsTests1636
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

set_option maxHeartbeats 10000000 in
theorem equationDP (V : ZFCModel.{0}) (L E : V.obj) :
    DP (singleC V) (fun r => Equations.Satisfies V L E (Xs V r) (O V r) (eval V r)) := by
  unfold Equations.Satisfies Equations.Valid Equations.Cmd Equations.Reads Equations.Step
    Xs O eval act tab datum
  cells1634
  exact (DF.input V).up.up.up.up.up.up.up.up.up.up
  all_goals cells1634

theorem passDP (D : GroupCode V) (m : SortKind) (L E : V.obj) :
    DP (singleC V) (Pass D m L E) :=
  (DP.sub (fieldDF V false (DF.input _)) (DF.const _ _)).both ((tableDP V m).both
    ((linearDP V m).both ((centralDP V m).both
      ((tokenDP V m D).both ((kindDP V m).both (equationDP V L E))))))

def gallery (D : GroupCode V) (m : SortKind) (L E : V.obj) : V.obj :=
  collect V fun r => V.mem r (pool D) ∧ Pass D m L E r

theorem gallery_iff (D : GroupCode V) (m : SortKind) (L E r : V.obj) :
    V.mem r (gallery D m L E) ↔ V.mem r (pool D) ∧ Pass D m L E r :=
  collect_iff (V.defineSet (pool D) _ (passDP D m L E)) r
end Records
end Interval
end IU1636.Relative
