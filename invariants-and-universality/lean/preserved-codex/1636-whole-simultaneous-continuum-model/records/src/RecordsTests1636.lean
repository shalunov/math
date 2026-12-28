import RecordsSignature1636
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

def TableTest (V : ZFCModel.{0}) (m : SortKind) (r : V.obj) :=
  V.mem (O V r) (Xs V r) ∧
  (∀ x y, V.mem x (Xs V r) → V.mem y (Xs V r) →
    V.mem (plus V m r x y) (Xs V r) ∧ V.mem (inv V m r x) (Xs V r) ∧
    V.mem (br V m r x y) (Xs V r) ∧ eval V r (invTag V m) x y = inv V m r x) ∧
  (∀ x, V.mem x (Xs V r) → plus V m r (O V r) x = x ∧ plus V m r (inv V m r x) x = O V r) ∧
  ∀ x y z, V.mem x (Xs V r) → V.mem y (Xs V r) → V.mem z (Xs V r) →
    plus V m r (plus V m r x y) z = plus V m r x (plus V m r y z)

def LinearTest (V : ZFCModel.{0}) (m : SortKind) (r : V.obj) :=
  ∀ x y z, V.mem x (Xs V r) → V.mem y (Xs V r) → V.mem z (Xs V r) →
    br V m r (plus V m r x y) z = plus V m r (br V m r x z) (br V m r y z) ∧
    br V m r x (plus V m r y z) = plus V m r (br V m r x y) (br V m r x z)

def CentralTest (V : ZFCModel.{0}) (m : SortKind) (r : V.obj) :=
  region V (O V r) ∧ ∀ x y, V.mem x (Xs V r) → V.mem y (Xs V r) →
    region V (br V m r x y) ∧ region V (com V m r x y) ∧
    (region V x → region V (inv V m r x) ∧ plus V m r x y = plus V m r y x ∧
      br V m r x y = O V r ∧ br V m r y x = O V r ∧ (region V y → region V (plus V m r x y)))

def TokenTest (D : GroupCode V) (m : SortKind) (r : V.obj) :=
  ∀ x y, V.mem x (Xs V r) → V.mem y (Xs V r) → region V x → region V y →
    token V (plus V m r x y) = Multiplication.mul V (Conjugation.code D) (token V x) (token V y)

def KindTest (V : ZFCModel.{0}) (m : SortKind) (r : V.obj) :=
  match m with
  | .group => ∀ x y, V.mem x (Xs V r) → V.mem y (Xs V r) → br V m r x y = com V m r x y
  | .ring => ∀ x y, V.mem x (Xs V r) → V.mem y (Xs V r) → plus V m r x y = plus V m r y x

def Pass (D : GroupCode V) (m : SortKind) (L E r : V.obj) :=
  V.sub (Xs V r) (world D) ∧ TableTest V m r ∧ LinearTest V m r ∧ CentralTest V m r ∧
    TokenTest D m r ∧ KindTest V m r ∧ Equations.Satisfies V L E (Xs V r) (O V r) (eval V r)

macro "slots1636" : tactic => `(tactic|
  simp only [com,inv,br,plus,Xs,O,eval,act,tab,region,token,Multiplication.mul]
  <;> cells1634)

variable (V : ZFCModel.{0}) (m : SortKind)
theorem tableDP : DP (singleC V) (TableTest V m) := by unfold TableTest;slots1636
theorem linearDP : DP (singleC V) (LinearTest V m) := by unfold LinearTest;slots1636
theorem centralDP : DP (singleC V) (CentralTest V m) := by unfold CentralTest;slots1636
theorem tokenDP (D : GroupCode V) : DP (singleC V) (TokenTest D m) := by unfold TokenTest;slots1636
theorem kindDP : DP (singleC V) (KindTest V m) := by cases m <;> unfold KindTest <;> slots1636
end Records
end Interval
end IU1636.Relative
