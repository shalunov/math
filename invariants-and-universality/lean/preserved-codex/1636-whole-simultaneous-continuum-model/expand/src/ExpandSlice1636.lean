import SignsHost1636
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
namespace Expand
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
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}

def Prefix (C : Cube G V.omega) (n : V.N) (φ : Point C.H → Point D) :=
  ∀ x y, (∀ i, i ≤ n → atN C x i = atN C y i) → φ x = φ y

def Slot (C : Cube G V.omega) (n i : V.N) (φ : Point C.H → Point D) :=
  ∀ x y z, Triple C n i x y z → φ z = φ x * φ y

def Allowed (C : Cube G V.omega) (n : V.N) (φ : Point C.H → Point D) :=
  ∀ i, i ≤ n → ∀ x, Compatible (atN C x i) (φ x)

def Letters (C : Cube G V.omega) (I : V.obj) (n : V.N) (x : Point C.H) :=
  ∀ i, i ≤ n → part G I (atN C x i)

def Active (C : Cube G V.omega) (I : V.obj) (n k : V.N) (φ ψ : Point C.H → Point D) :=
  Prefix C n ψ ∧ Allowed C n ψ ∧ (∀ i, i < k → Slot C n i ψ) ∧
    ∀ x, Letters C I n x → ψ x = φ x

def sectionAt (d : Internal φ) (h : Slot C n i φ) (x : Point C.H) : Arrow G D where
  val u := φ (put C x i u)
  df u := d (putD C (DG.const _ _) (DN.const _ _) u)
  times _ _ := h _ _ _ (Signs.put_triple _ _ _ _ _)

theorem kills (d : Internal φ) (h : Slot C n i φ) (x : Point C.H) :
    Compatible (atN C x i) (φ x) := by
  let f := sectionAt d h x
  have t : f.val (atN C x i) = φ x := congrArg φ (kept C x i)
  intro m p
  rw [←t,←f.pow,p,f.one]

theorem allowed (d : Internal φ) (h : Linear C n φ) : Allowed C n φ :=
  fun i l => kills d (fun x y z => h.2 i x y z l)

end Expand
end Interval
end IU1636.Relative
