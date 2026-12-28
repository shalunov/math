import SignsSwap1636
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
namespace Signs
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

variable (C : Cube G V.omega) (B : Cube D V.omega) (φ : Point C.H → Point D)

def terms (k : V.N) (x : Point C.H) :=
  assemble B (fun i => φ (swap C x i k))

def insert (k : V.N) (x : Point C.H) := φ x * (accum B (terms C B φ k x) k)⁻¹

theorem coords (d : Internal φ) (x : Point C.H) (k : V.N) :
    SequenceD (fun i => φ (swap C x i k)) :=
  fun i => d (swapD C (DG.const _ _) i (DN.const _ _))

theorem at_term (d : Internal φ) (k : V.N) (x : Point C.H) (i : V.N) :
    atN B (terms C B φ k x) i = φ (swap C x i k) :=
  at_assemble B (coords C φ d x k) i

theorem termsD (d : Internal φ) {x : 𝒳 → Point C.H} {k : 𝒳 → V.N} (a : DG 𝒞 x) (b : DN 𝒞 k) :
    DG 𝒞 (fun t => terms C B φ (k t) (x t)) :=
  assembleD B (φ:=fun t i => φ (swap C (x t) i (k t)))
    (fun _ => coords C φ d _ _) (fun i => d (swapD C a.up.up i b.up.up))

theorem insertD (d : Internal φ) {x : 𝒳 → Point C.H} {k : 𝒳 → V.N} (a : DG 𝒞 x) (b : DN 𝒞 k) :
    DG 𝒞 (fun t => insert C B φ (k t) (x t)) :=
  (d a).mul (accumD B (termsD C B φ d a b) b).inv

theorem measurable (d : Internal φ) (k : V.N) (l : Law R)
    (h : Regular (chart C P₁) R φ) : Regular (chart C P₁) R (insert C B φ k) := by
  intro Z A x a m
  apply l.mul a (h a m)
  apply l.inv a
  apply accum_plot B l a (fun i => (termsD C B φ d (m.dg i) (DN.const _ _)).val)
  intro i _
  simp only [at_term C B φ d]
  exact h a (swap_plot C i k a m)

end Signs
end Interval
end IU1636.Relative
