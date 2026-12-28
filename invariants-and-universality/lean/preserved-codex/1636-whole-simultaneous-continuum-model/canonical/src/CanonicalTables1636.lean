import CanonicalOutput1636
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
namespace Canonical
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
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}
open Discrete (Total Bundle Placed Accepts)
open Operation (AddAt)
open Summands (Into)
open Values (Linear)
open Signs (Alternating)
variable {S₁ T₁ N₁ W₁ F₁ B₁ J₁ Θ Z₀ X₀ X₁ Y₁ F₀ : V.obj}
variable {r₁ : Realization (G:=G) P₁} {r₂ : Realization (G:=D) R}
variable {φ : Point C.H → Point D}

def Joint (V : Sets.{0}) (n X M K D T H f : V.obj) :=
  ∃ B, (∀ x, V.mem x B ↔ V.Map x n X) ∧ V.Map f B D ∧
  (∀ i, V.mem i n → ∀ x y z, V.mem x B → V.mem y B → V.mem z B →
    AddAt V n i x y z M → V.app f z = V.productAt T (V.app f x) (V.app f y)) ∧
  ∀ Z E h, Discrete.Sigma V Z E → V.Map h Z B →
    (∀ i, V.mem i n → Bits V Z E K (fun t => V.app (V.app h t) i)) →
    Bits V Z E H (fun t => V.app f (V.app h t))

def Vanishes (V : Sets.{0}) (n X o f : V.obj) :=
  ∀ x, V.Map x n X → ∀ i j, V.mem i j → V.mem j n → V.app x i = V.app x j → V.app f x = o

def Axes (V : Sets.{0}) (n X M : V.obj) :=
  Total V n X ∧ Total V n M ∧ ∀ i, V.mem i n →
    V.AtMost (V.app X i) (V.power V.omega) ∧
    ∃ o J, AbelianOn V (V.app X i) (V.app M i) o J

def Args (V : Sets.{0}) (n X x : V.obj) :=
  Total V n x ∧ ∀ i, V.mem i n → V.mem (V.app x i) (V.app X i)

def Separate (V : Sets.{0}) (n X M D T f : V.obj) :=
  ∃ B, (∀ x, V.mem x B ↔ Args V n X x) ∧ V.Map f B D ∧
    ∀ i, V.mem i n → ∀ x y z, V.mem x B → V.mem y B → V.mem z B →
      AddAt V n i x y z (V.app M i) → V.app f z = V.productAt T (V.app f x) (V.app f y)

def Shared (V : Sets.{0}) (n X M D T f : V.obj) :=
  ∃ B, (∀ x, V.mem x B ↔ V.Map x n X) ∧ V.Map f B D ∧
    ∀ i, V.mem i n → ∀ x y z, V.mem x B → V.mem y B → V.mem z B →
      AddAt V n i x y z M → V.app f z = V.productAt T (V.app f x) (V.app f y)

def Matches (V : Sets.{0}) (n X M Y F w : V.obj) (a : V.obj → V.obj) :=
  ∃ L h, Bundle V n X L ∧ Placed V n X M L Y F h ∧
    ∀ x, Args V n X x → ∃ y, V.Map y n Y ∧
      (∀ i, V.mem i n → V.app y i = V.app h (V.ordered i (V.app x i))) ∧ V.app w y = a x

def Common (V : Sets.{0}) (n X M Y F w : V.obj) (a : V.obj → V.obj) :=
  ∃ h, Into V X M Y F h ∧ ∀ x, V.Map x n X → ∃ y, V.Map y n Y ∧
    (∀ i, V.mem i n → V.app y i = V.app h (V.app x i)) ∧ V.app w y = a x

def Mixed (V : Sets.{0}) (n Y F D T w : V.obj) :=
  ∀ X M, Axes V n X M →
    (∀ f, Separate V n X M D T f → Matches V n X M Y F w (V.app f)) ∧
    (∀ U L o J f, AbelianOn V U L o J → V.AtMost U (V.power V.omega) → Separate V n X M U L f →
      ∃ q, Into V U L D T q ∧ Matches V n X M Y F w (fun x => V.app q (V.app f x)))

def Skew (V : Sets.{0}) (n Y F D T p w : V.obj) :=
  ∀ X M o I, AbelianOn V X M o I → V.AtMost X (V.power V.omega) →
    (∀ f, Shared V n X M D T f → Vanishes V n X p f → Common V n X M Y F w (V.app f)) ∧
    (∀ U L b J f, AbelianOn V U L b J → V.AtMost U (V.power V.omega) → Shared V n X M U L f →
      Vanishes V n X b f → ∃ q, Into V U L D T q ∧ Common V n X M Y F w (fun x => V.app q (V.app f x)))

def Hosts (V : Sets.{0}) :=
  ∃ Y F o I K D T p J H, StandardAbelian V Y F o I K ∧ StandardAbelian V D T p J H ∧
    DX V D T ∧ Accepts V D T ∧
    ∀ n, V.mem n V.omega → n ≠ V.empty →
      ∃ w a, Joint V n Y F K D T H w ∧ Mixed V n Y F D T w ∧
        Joint V n Y F K D T H a ∧ Vanishes V n Y p a ∧ Skew V n Y F D T p a

end Canonical
end Interval
end IU1636.Relative
