import ConjugationRelative1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

/-- Alternating and the derivation form of Jacobi. Both operations
are arbitrary internal binary operations, with no chosen basis. -/
def Bracket (V : Sets.{0}) (X o : V.obj) (p b : V.obj → V.obj → V.obj) :=
  (∀ x, V.mem x X → b x x = o) ∧
  ∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    b x (p y z) = p (b x y) (b x z) ∧ b (p x y) z = p (b x z) (b y z) ∧
    b x (b y z) = p (b (b x y) z) (b y (b x z))

def Lie (V : Sets.{0}) (X P o I M : V.obj) :=
  Conjugation.GroupOn V X P o I ∧
  (∀ x y, V.mem x X → V.mem y X → V.productAt P x y = V.productAt P y x) ∧
  Table V X M ∧ Bracket V X o (V.productAt P) (V.productAt M)

def Linear (V : Sets.{0}) (K A B e X : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) :=
  (∀ a x y, V.mem a K → V.mem x X → V.mem y X →
    μ (V.ordered V.empty a) x y = μ (V.ordered V.empty a) x x) ∧
  (∀ x, V.mem x X → μ (V.ordered V.empty e) x x = x) ∧
  (∀ a b x, V.mem a K → V.mem b K → V.mem x X →
    μ (V.ordered V.empty (V.productAt B a b)) x x =
      μ (V.ordered V.empty a) (μ (V.ordered V.empty b) x x) (μ (V.ordered V.empty b) x x) ∧
    μ (V.ordered V.empty (V.productAt A a b)) x x =
      μ V.one (μ (V.ordered V.empty a) x x) (μ (V.ordered V.empty b) x x)) ∧
  ∀ a x y, V.mem a K → V.mem x X → V.mem y X →
    μ (V.ordered V.empty a) (μ V.one x y) (μ V.one x y) =
      μ V.one (μ (V.ordered V.empty a) x x) (μ (V.ordered V.empty a) y y) ∧
    μ V.empty (μ (V.ordered V.empty a) x x) y =
      μ (V.ordered V.empty a) (μ V.empty x y) (μ V.empty x y) ∧
    μ V.empty x (μ (V.ordered V.empty a) y y) =
      μ (V.ordered V.empty a) (μ V.empty x y) (μ V.empty x y)

def Model (V : Sets.{0}) (K A B e L E X P o I M H : V.obj) :=
  Lie V X P o I M ∧ Chart V L X H ∧
    (∀ x y, V.mem x X → V.mem y X →
      run V H V.empty x y = V.productAt M x y ∧ run V H V.one x y = V.productAt P x y ∧
      run V H V.two x y = V.app I x) ∧ Linear V K A B e X (run V H) ∧
    Language.Satisfies V L E X o (run V H)

def Failure (V : Sets.{0}) (K A B e L E : V.obj) :=
  ∃ X P o I M H, Model V K A B e L E X P o I M H ∧
    ∃ q w, V.mem q X ∧ V.mem w X ∧ ¬V.productAt M (V.productAt M q w) w = o

def Family (V : Sets.{0}) (U : V.obj) :=
  ∀ t, V.mem t U → ∃ X P o I M, t = V.ordered (V.ordered X P) (V.ordered o M) ∧
    Lie V X P o I M ∧ V.AtMost X V.omegaTwo

def Embedding (V : Sets.{0}) (X P M Y Q N : V.obj) :=
  ∃ f, V.Map f X Y ∧ V.InjOn f X ∧
    ∀ x y, V.mem x X → V.mem y X →
      V.app f (V.productAt P x y) = V.productAt Q (V.app f x) (V.app f y) ∧
      V.app f (V.productAt M x y) = V.productAt N (V.app f x) (V.app f y)

def Covers (V : Sets.{0}) (K A B e L E U : V.obj) :=
  Family V U ∧ ∀ X P o I M H, Model V K A B e L E X P o I M H → V.AtMost X V.omegaTwo →
    ∃ Y Q w N, V.mem (V.ordered (V.ordered Y Q) (V.ordered w N)) U ∧ Embedding V X P M Y Q N

def Minimum (V : Sets.{0}) (K A B e L E T : V.obj) :=
  (∃ U, Covers V K A B e L E U ∧ V.Equinum U T) ∧
    ∀ U, Covers V K A B e L E U → V.AtMost T U

def Negative (V : Sets.{0}) :=
  ∀ T, V.Next V.omegaTwo T → ∀ K A B z e, Field V K A B z e → V.AtMost K V.omegaTwo →
    ∃ L, Alphabet V K L ∧ ∀ E, Failure V K A B e L E → Minimum V K A B e L E T

end Derivation
end Interval
end IU1636.Relative
