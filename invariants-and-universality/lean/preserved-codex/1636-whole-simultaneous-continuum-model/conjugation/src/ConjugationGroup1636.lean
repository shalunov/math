import NilRelative1636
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
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

def GroupOn (V : Sets.{0}) (X M o I : V.obj) :=
  Table V X M ∧ V.Map I X X ∧ V.mem o X ∧
  (∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    V.productAt M (V.productAt M x y) z = V.productAt M x (V.productAt M y z)) ∧
  (∀ x, V.mem x X → V.productAt M o x = x ∧ V.productAt M x o = x) ∧
  ∀ x, V.mem x X → V.productAt M (V.app I x) x = o ∧ V.productAt M x (V.app I x) = o

def Book (V : Sets.{0}) (X M o I E : V.obj) :=
  GroupOn V X M o I ∧ ∃ H, Expansion.Chart V V.two X H ∧
    (∀ x y, V.mem x X → V.mem y X →
      Expansion.run V H V.empty x y = V.productAt M x y ∧ Expansion.run V H V.one x y = V.app I x) ∧
    Satisfies V V.two E X o (Expansion.run V H)

def Failure (V : Sets.{0}) (E : V.obj) :=
  ∃ X M o I, Book V X M o I E ∧ ∃ q w, V.mem q X ∧ V.mem w X ∧
    ¬ V.productAt M (V.productAt M (V.productAt M q w) (V.app I q)) w =
      V.productAt M w (V.productAt M (V.productAt M q w) (V.app I q))

def Family (V : Sets.{0}) (U : V.obj) :=
  ∀ H, V.mem H U → ∃ X M o I, H = V.ordered X M ∧ GroupOn V X M o I ∧ V.AtMost X V.omegaTwo

def Covers (V : Sets.{0}) (E U : V.obj) :=
  Family V U ∧ ∀ X M o I, Book V X M o I E → V.AtMost X V.omegaTwo →
    ∃ Y N, V.mem (V.ordered Y N) U ∧ Language.Hom V X M Y N

def Minimum (V : Sets.{0}) (E T : V.obj) :=
  (∃ U, Covers V E U ∧ V.Equinum U T) ∧ ∀ U, Covers V E U → V.AtMost T U

def Negative (V : Sets.{0}) :=
  ∀ T, V.Next V.omegaTwo T → ∀ E, Failure V E → Minimum V E T

def group (h : GroupOn V.toSets X M o I) : GroupCode V :=
  ⟨X,M,o,I,h.2.2.1,h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem native (G : GroupCode V) : GroupOn V.toSets G.carrier G.mul G.id G.inv :=
  ⟨G.binary,G.unary,G.unit_mem,G.assoc,G.unit_law,G.inv_law⟩

variable (G : GroupCode V)

abbrev code := V.ordered G.carrier G.mul

theorem semi : Semi V (code G) :=
  to_semi ⟨G.binary,⟨_,G.unit_mem⟩,G.assoc⟩

theorem atPoint (x y : Point G) : mul V (code G) x.v y.v = (x*y).v :=
  (tableDF (native G).1 x.mem y.mem).symm

theorem embedding_iff (H : GroupCode V) :
    Language.Hom V.toSets G.carrier G.mul H.carrier H.mul ↔ ∃ f, IU16410.Embedding G H f := by
  constructor
  · rintro ⟨f,h,j,p⟩
    refine ⟨f,⟨h,?_,p⟩,j⟩
    let t : Point H := ⟨V.app f G.id,(h.2 _ G.unit_mem).1⟩
    have e : t = t * t := by
      apply Point.ext
      have u := p _ _ G.unit_mem G.unit_mem
      rw [(G.unit_law _ G.unit_mem).1] at u
      exact u
    have w : (1 : Point H) = t := mul_left_cancel ((mul_one t).trans e)
    exact congrArg Point.v w.symm
  rintro ⟨f,⟨h,_,p⟩,j⟩
  exact ⟨f,h,j,p⟩

end Conjugation
end Interval
end IU1636.Relative
