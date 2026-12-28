import ExpansionCharts1636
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
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

def Laws (V : Sets.{0}) (K A B e X o : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) :=
  (∀ x y z, V.mem x X → V.mem y X → V.mem z X → 
      (μ V.one (μ V.one x y) z) = (μ V.one x (μ V.one y z))) ∧
  (∀ x y, V.mem x X → V.mem y X → 
      (μ V.one x y) = (μ V.one y x)) ∧
  (∀ x, V.mem x X → 
      (μ V.one x o) = x) ∧
  (∀ x y, V.mem x X → V.mem y X → 
      (μ V.two x y) = (μ V.two x x)) ∧
  (∀ x, V.mem x X → 
      (μ V.one x (μ V.two x x)) = o) ∧
  (∀ x y z, V.mem x X → V.mem y X → V.mem z X → 
      (μ V.empty x (μ V.one y z)) = (μ V.one (μ V.empty x y) (μ V.empty x z))) ∧
  (∀ x y z, V.mem x X → V.mem y X → V.mem z X → 
      (μ V.empty (μ V.one x y) z) = (μ V.one (μ V.empty x z) (μ V.empty y z))) ∧
  (∀ x y z, V.mem x X → V.mem y X → V.mem z X → 
      (μ V.empty (μ V.empty x y) z) = (μ V.empty x (μ V.empty y z))) ∧
  (∀ a x y, V.mem a K → V.mem x X → V.mem y X → 
      (μ (V.ordered V.empty a) x y) = (μ (V.ordered V.empty a) x x)) ∧
  (∀ x, V.mem e K → V.mem x X → 
      (μ (V.ordered V.empty e) x x) = x) ∧
  (∀ a b x, V.mem a K → V.mem b K → V.mem x X → 
      (μ (V.ordered V.empty (V.productAt B a b)) x x) = (μ (V.ordered V.empty a) (μ (V.ordered V.empty b) x x) (μ (V.ordered V.empty b) x x))) ∧
  (∀ a b x, V.mem a K → V.mem b K → V.mem x X → 
      (μ (V.ordered V.empty (V.productAt A a b)) x x) = (μ V.one (μ (V.ordered V.empty a) x x) (μ (V.ordered V.empty b) x x))) ∧
  (∀ a x y, V.mem a K → V.mem x X → V.mem y X → 
      (μ (V.ordered V.empty a) (μ V.one x y) (μ V.one x y)) = (μ V.one (μ (V.ordered V.empty a) x x) (μ (V.ordered V.empty a) y y))) ∧
  (∀ a x y, V.mem a K → V.mem x X → V.mem y X → 
      (μ V.empty (μ (V.ordered V.empty a) x x) y) = (μ (V.ordered V.empty a) (μ V.empty x y) (μ V.empty x y))) ∧
  (∀ a x y, V.mem a K → V.mem x X → V.mem y X → 
      (μ V.empty x (μ (V.ordered V.empty a) y y)) = (μ (V.ordered V.empty a) (μ V.empty x y) (μ V.empty x y)))

def Fits (V : Sets.{0}) (K A B e L E X o H M : V.obj) :=
  Chart V L X H ∧ Table V X M ∧ V.mem o X ∧
  (∀ x y, V.mem x X → V.mem y X → V.productAt M x y = run V H V.empty x y) ∧
  Laws V K A B e X o (run V H) ∧ Satisfies V L E X o (run V H)

def FailsTriple (V : Sets.{0}) (K A B e L E : V.obj) :=
  ∃ X o H M, Fits V K A B e L E X o H M ∧ ∃ x z b, V.mem x X ∧ V.mem z X ∧ V.mem b X ∧
    ¬V.productAt M (V.productAt M x z) b = o

def Covers (V : Sets.{0}) (K A B e L E U : V.obj) :=
  Family V U ∧ ∀ X o H M, Fits V K A B e L E X o H M → V.AtMost X V.omegaTwo →
    ∃ Y N, V.mem (V.ordered Y N) U ∧ Hom V X M Y N

def Exact (V : Sets.{0}) (K A B e L E T : V.obj) :=
  (∃ U, Covers V K A B e L E U ∧ V.Equinum U T) ∧
    ∀ U, Covers V K A B e L E U → V.AtMost T U

def NegativeAssoc (V : Sets.{0}) :=
  ∀ T, V.Next V.omegaTwo T → ∀ K A B e, Ground V K A B e → V.AtMost K V.omegaTwo →
    ∃ L, Alphabet V K L ∧ ∀ E, FailsTriple V K A B e L E → Exact V K A B e L E T

end Expansion
end Interval
end IU1636.Relative
