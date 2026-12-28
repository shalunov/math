import RecordsOperator1636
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

def GoodAlphabet (V : ZFCModel.{0}) (m : SortKind) (L : V.obj) :=
  match m with
  | .group => L = V.two
  | .ring => Alphabet V.toSets V.empty L

def prodTag (V : ZFCModel.{0}) (m : SortKind) :=
  match m with | .group => V.empty | .ring => V.one
def invTag (V : ZFCModel.{0}) (m : SortKind) :=
  match m with | .group => V.one | .ring => V.two
def brTag (V : ZFCModel.{0}) (m : SortKind) :=
  match m with | .group => V.two | .ring => V.empty

def num (V : ZFCModel.{0}) := V.succ V.two

theorem tags (V : ZFCModel.{0}) (m : SortKind) :
    V.mem (prodTag V m) (num V) ∧ V.mem (invTag V m) (num V) ∧ V.mem (brTag V m) (num V) := by
  have v (i) := (V.mem_succ V.two i).mpr
  have b := v _ (.inl (two_tags V).1)
  have c := v _ (.inl (two_tags V).2.1)
  have d := v _ (.inr rfl)
  cases m
  · exact ⟨b,c,d⟩
  exact ⟨c,d,b⟩

def world (D : GroupCode V) := cross V V.two (cross V V.omegaTwo D.carrier)
def region (V : ZFCModel.{0}) (x : V.obj) := π₀ V x = V.empty
def token (V : ZFCModel.{0}) (x : V.obj) := π₁ V (π₁ V x)

def mark (V : ZFCModel.{0}) (X o T : V.obj) := V.ordered X (V.ordered o T)
def tab (V : ZFCModel.{0}) (r : V.obj) := π₁ V (π₁ V r)
def O (V : ZFCModel.{0}) (r : V.obj) := π₀ V (π₁ V r)
def Xs (V : ZFCModel.{0}) (r : V.obj) := π₀ V r
def eval (V : ZFCModel.{0}) (r : V.obj) := act V (tab V r)
def plus (V : ZFCModel.{0}) (m : SortKind) (r : V.obj) := eval V r (prodTag V m)
def inv (V : ZFCModel.{0}) (m : SortKind) (r x : V.obj) := eval V r (invTag V m) x x
def br (V : ZFCModel.{0}) (m : SortKind) (r : V.obj) := eval V r (brTag V m)
def com (V : ZFCModel.{0}) (m : SortKind) (r x y : V.obj) :=
  plus V m r (plus V m r (plus V m r x y) (inv V m r x)) (inv V m r y)

def pool (D : GroupCode V) := cross V (V.power (world D)) (cross V (world D)
  (V.power (cross V (cross V (num V) (cross V (world D) (world D))) (world D))))

theorem in_pool (a : V.sub X (world D')) (u : V.mem o X) (t : Chart V.toSets (num V) X T) :
    V.mem (mark V X o T) (pool D') := by
  refine pair_mem ((V.laws.power_spec _ _).mpr a) (pair_mem (a _ u) ((V.laws.power_spec _ _).mpr ?_))
  intro z b
  have g := chart_map.mp t
  obtain ⟨k,h,rfl⟩ := g.1 _ b
  refine pair_mem ?_ (a _ (g.2 _ h).1)
  obtain ⟨l,j,e,y,rfl⟩ := (cross_spec V _ _ _).mp h
  obtain ⟨x,v,p,q,rfl⟩ := (cross_spec V _ _ _).mp y
  exact pair_mem e (pair_mem (a _ p) (a _ q))

theorem token_mem (a : V.mem x (world D')) : V.mem (token V x) D'.carrier :=
  Multiplication.second (Multiplication.second a)
end Records
end Interval
end IU1636.Relative
