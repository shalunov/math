import FiniteFormFeed1636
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
namespace FiniteForm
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

def val (G : GroupCode V) (f x : V.obj) := Point.read G (V.ev f x)

theorem formD {n f : 𝒳 → V.obj} (a : DF 𝒞 n) (b : DF 𝒞 f) :
    DP 𝒞 (fun t => Form U X M (n t) (val G (f t))) := by
  unfold Form
  apply DP.every
  apply DP.imp (DP.mem (DF.here _) a.up)
  apply DP.every
  apply DP.every
  apply DP.every
  apply DP.imp (wordD a.up.up.up.up DF.here2)
  apply DP.imp (wordD a.up.up.up.up DF.here1)
  apply DP.imp (wordD a.up.up.up.up (DF.here _))
  apply DP.imp (alignedD a.up.up.up.up DF.here3 DF.here2 DF.here1 (DF.here _))
  exact IU16410.DP.eqG (DG.read (b.up.up.up.up.ev (DF.here _)))
    ((DG.read (b.up.up.up.up.ev DF.here2)).mul (DG.read (b.up.up.up.up.ev DF.here1)))

variable (C : Cube G V.omega) (w : Bilinear G G G) (U X M : V.obj)

def Fits (n : V.N) (K f : V.obj) :=
  V.Map K n.next.val (Pool V U G.carrier) ∧ Labels G X M n.next.val K ∧
  ∀ t, Word V U X n.next.val t → run C w (feed C K t) n = val G f t

def Universal (n : V.N) :=
  ∀ f, Form U X M n.next.val (val G f) → ∃ K, Fits C w U X M n K f

theorem fitsD {n : 𝒳 → V.N} {K f : 𝒳 → V.obj} (a : DN 𝒞 n) (b : DF 𝒞 K) (c : DF 𝒞 f) :
    DP 𝒞 (fun t => Fits C w U X M (n t) (K t) (f t)) := by
  unfold Fits
  apply DP.both (DP.graph b a.next (DF.const _ _))
  apply DP.both (labelsD a.next b)
  apply DP.every
  apply DP.imp (wordD a.next.up (DF.here _))
  exact IU16410.DP.eqG (runD C w (feedD C b.up (DF.here _)) a.up)
    (DG.read (c.up.ev (DF.here _)))

theorem universalD {n : 𝒳 → V.N} (a : DN 𝒞 n) :
    DP 𝒞 (fun t => Universal C w U X M (n t)) :=
  DP.every ((formD a.next.up (DF.here _)).imp
    (DP.some (fitsD C w U X M a.up.up (DF.here _) DF.here1)))

end FiniteForm
end Interval
end IU1636.Relative
