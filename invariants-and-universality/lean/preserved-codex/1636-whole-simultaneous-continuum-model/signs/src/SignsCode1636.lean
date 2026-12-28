import SignsIterate1636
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

def act (G D : GroupCode V) (t : V.obj) (x : Point G) :=
  Point.read D (V.ev t x.v)

theorem actD {t : 𝒳 → V.obj} {x : 𝒳 → Point G} (d : DF 𝒞 t) (e : DG 𝒞 x) :
    DG 𝒞 (fun z => act G D (t z) (x z)) := DG.read (d.ev e.val)

theorem active (G D : GroupCode V) (t : V.obj) : Internal (act G D t) :=
  fun a => actD (DF.const _ _) a

def codes (G D : GroupCode V) := FiniteForm.Pool V G.carrier D.carrier

def save (φ : Point G → Point D) :=
  vec V G.carrier (fun i => (φ (Point.read G i)).v)

theorem saved {φ : Point G → Point D} (d : Internal φ) : V.mem (save φ) (codes G D) :=
  FiniteForm.pooled (fun _ h => h) (vector (α:=fun i => (φ (Point.read G i)).v)
    (fun i => (d (DG.read i)).val) (fun _ _ => Point.mem _))

theorem recover {φ : Point G → Point D} (d : Internal φ) : act G D (save φ) = φ := by
  funext x
  unfold act save
  rw [Interval.read (X:=D.carrier) (α:=fun i => (φ (Point.read G i)).v)
    (fun i => (d (DG.read i)).val) (fun _ _ => Point.mem _) x.mem,Point.read_v,Point.read_v]

variable (C : Cube G V.omega) (B : Cube D V.omega)
def advance (k : V.N) (t : V.obj) := save (insert C B (act C.H D t) k)

theorem evalD {k : 𝒳 → V.N} {t : 𝒳 → V.obj} {x : 𝒳 → Point C.H}
    (a : DN 𝒞 k) (b : DF 𝒞 t) (c : DG 𝒞 x) :
    DG 𝒞 (fun z => insert C B (act C.H D (t z)) (k z) (x z)) := by
  refine (actD b c).mul (accumD B ?_ a).inv
  exact assembleD B (φ:=fun z i => act C.H D (t z) (swap C (x z) i (k z)))
    (fun z => coords C _ (active _ _ (t z)) _ _)
    (fun i => actD b.up.up (swapD C c.up.up i a.up.up))

theorem advanceD {k : 𝒳 → V.N} {t : 𝒳 → V.obj} (a : DN 𝒞 k) (b : DF 𝒞 t) :
    DF 𝒞 (fun z => advance C B (k z) (t z)) :=
  vectorsDF (φ:=fun z i => (insert C B (act C.H D (t z)) (k z) (Point.read C.H i)).v)
    (fun _ {_ _ _} i => (evalD C B (DN.const _ _) (DF.const _ _) (DG.read i)).val)
    (evalD C B a.up.up b.up.up (DG.read (DF.here _))).val

end Signs
end Interval
end IU1636.Relative
