import IntervalEquations1636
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


open IU16410 (Sets)
namespace Language
def Cmd (V : Sets.{0}) (K i c : V.obj) :=
  c = V.empty ∨ (∃ j, V.mem j V.omega ∧ c = V.ordered V.empty j) ∨
    ∃ l a b, V.mem l K ∧ V.mem a i ∧ V.mem b i ∧
      c = V.ordered V.one (V.ordered l (V.ordered a b))

def Valid (V : Sets.{0}) (K n p : V.obj) :=
  V.mem n V.omega ∧ (∃ S, V.Map p n S) ∧ ∀ i, V.mem i n → Cmd V K i (V.app p i)

def Step (V : Sets.{0}) (K o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) (v r i c y : V.obj) :=
  (c = V.empty ∧ y = o) ∨
  (∃ j, V.mem j V.omega ∧ c = V.ordered V.empty j ∧ y = V.app v j) ∨
    ∃ l a b, V.mem l K ∧ V.mem a i ∧ V.mem b i ∧
      c = V.ordered V.one (V.ordered l (V.ordered a b)) ∧
      y = μ l (V.app r a) (V.app r b)

def Reads (V : Sets.{0}) (K X o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) (v r n p : V.obj) :=
  V.Map r n X ∧ ∀ i, V.mem i n → Step V K o μ v r i (V.app p i) (V.app r i)

def Satisfies (V : Sets.{0}) (K E X o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) :=
  ∀ n p i j, V.mem (V.ordered (V.ordered n p) (V.ordered i j)) E → Valid V K n p → V.mem i n → V.mem j n →
    ∀ v r, V.Map v V.omega X → Reads V K X o μ v r n p → V.app r i = V.app r j


def Table (V : Sets.{0}) (X M : V.obj) :=
  ∃ B, V.Product X X B ∧ V.Map M B X

def Semigroup (V : Sets.{0}) (X M : V.obj) :=
  Table V X M ∧ (∃ x, V.mem x X) ∧
  ∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    V.productAt M (V.productAt M x y) z = V.productAt M x (V.productAt M y z)

def Model (V : Sets.{0}) (E X M o : V.obj) :=
  Semigroup V X M ∧ V.mem o X ∧
  (∀ x, V.mem x X → V.productAt M o x = o ∧ V.productAt M x o = o) ∧
  Satisfies V V.one E X o (fun _ => V.productAt M)

def Fails (V : Sets.{0}) (E : V.obj) :=
  ∃ X M o, Model V E X M o ∧ ∃ a z b, V.mem a X ∧ V.mem z X ∧ V.mem b X ∧
    ¬V.productAt M (V.productAt M a z) b = o

def Hom (V : Sets.{0}) (X M Y N : V.obj) :=
  ∃ f, V.Map f X Y ∧ V.InjOn f X ∧
    ∀ x y, V.mem x X → V.mem y X →
      V.app f (V.productAt M x y) = V.productAt N (V.app f x) (V.app f y)

def Family (V : Sets.{0}) (U : V.obj) :=
  ∀ H, V.mem H U → ∃ X M, H = V.ordered X M ∧ Semigroup V X M ∧ V.AtMost X V.omegaTwo

def Universal (V : Sets.{0}) (E U : V.obj) :=
  Family V U ∧ ∀ X M o, Model V E X M o → V.AtMost X V.omegaTwo →
    ∃ Y N, V.mem (V.ordered Y N) U ∧ Hom V X M Y N

def Minimum (V : Sets.{0}) (E T : V.obj) :=
  (∃ U, Universal V E U ∧ V.Equinum U T) ∧
    ∀ U, Universal V E U → V.AtMost T U

def Negative (V : Sets.{0}) :=
  ∀ T, V.Next V.omegaTwo T → ∀ E, Fails V E → Minimum V E T

end Language
end Interval
end IU1636.Relative
