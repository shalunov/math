import NetworkFinal1636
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
namespace Operation
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}
open Network (Machine profile size src op Args)
open Discrete (Total AbelianOn Bundle Placed StandardAbelian)
variable {N O L₀ Λ Θ Γ η ξ φ μ υ : V.obj}
variable {D : Machine V A b} {r : Realization (G:=D.B.H) D.PP}

def Signature (V : Sets.{0}) (A N : V.obj) :=
  V.AtMost A V.omega ∧ V.Map N A V.omega ∧ ∀ a, V.mem a A → V.app N a ≠ V.empty

def Inputs (V : Sets.{0}) (X s n t : V.obj) :=
  Total V n t ∧ ∀ i, V.mem i n → V.mem (V.app t i) (V.app X (V.app s i))

def AddAt (V : Sets.{0}) (n i x y z P : V.obj) :=
  V.app z i = V.productAt P (V.app x i) (V.app y i) ∧
    ∀ j, V.mem j n → j ≠ i → V.app x j = V.app y j ∧ V.app x j = V.app z j

def ArrowTable (V : Sets.{0}) (X M s d n F : V.obj) :=
  ∃ B, (∀ t, V.mem t B ↔ Inputs V X s n t) ∧ V.Map F B (V.app X d) ∧
  ∀ i, V.mem i n → ∀ x y z, V.mem x B → V.mem y B → V.mem z B →
    AddAt V n i x y z (V.app M (V.app s i)) →
    V.app F z = V.productAt (V.app M d) (V.app F x) (V.app F y)

def Diagram (V : Sets.{0}) (A N S X M s d p : V.obj) :=
  V.AtMost S V.omega ∧ Total V S X ∧ Total V S M ∧ Total V A s ∧ V.Map d A S ∧ Total V A p ∧
  (∀ i, V.mem i S → V.AtMost (V.app X i) (V.power V.omega) ∧
    ∃ o J, AbelianOn V (V.app X i) (V.app M i) o J) ∧
  ∀ a, V.mem a A → V.Map (V.app s a) (V.app N a) S ∧
    ArrowTable V X M (V.app s a) (V.app d a) (V.app N a) (V.app p a)

def BorelOp (V : Sets.{0}) (Y F K n B g : V.obj) :=
  V.Map g B Y ∧
  (∀ i, V.mem i n → ∀ x y z, V.mem x B → V.mem y B → V.mem z B →
    AddAt V n i x y z F → V.app g z = V.productAt F (V.app g x) (V.app g y)) ∧
  ∀ Z E f, Discrete.Sigma V Z E → V.Map f Z B →
    (∀ i, V.mem i n → Bits V Z E K (fun t => V.app (V.app f t) i)) →
    Bits V Z E K (fun t => V.app g (V.app f t))

def Tables (V : Sets.{0}) (A N Y F K T : V.obj) :=
  Total V A T ∧ ∀ a, V.mem a A → ∃ B,
    (∀ t, V.mem t B ↔ V.Map t (V.app N a) Y) ∧ BorelOp V Y F K (V.app N a) B (V.app T a)

def Commutes (V : Sets.{0}) (A N X s d p Y T h : V.obj) :=
  ∀ a, V.mem a A → ∀ x, Inputs V X (V.app s a) (V.app N a) x →
    ∃ y, V.Map y (V.app N a) Y ∧
      (∀ i, V.mem i (V.app N a) → V.app y i =
        V.app h (V.ordered (V.app (V.app s a) i) (V.app x i))) ∧
      V.app (V.app T a) y = V.app h (V.ordered (V.app d a) (V.app (V.app p a) x))

def Cycles (V : Sets.{0}) :=
  ∀ A N, Signature V A N →
    ∃ Y F o J K T, StandardAbelian V Y F o J K ∧ Tables V A N Y F K T ∧
      ∀ S X M s d p, Diagram V A N S X M s d p →
        ∃ L h, Bundle V S X L ∧ Placed V S X M L Y F h ∧ Commutes V A N X s d p Y T h

end Operation
end Interval
end IU1636.Relative
