import PaletteCube1636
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
namespace Palette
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
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}

theorem all_points {ρ : Point G → V.obj → Prop} (a : Family V Z A)
    (h : V.AtMost G.carrier V.omega)
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G} {v},
      DG 𝒞 x → DF 𝒞 v → DP 𝒞 (fun t => ρ (x t) (v t)))
    (u : ∀ x, Event V Z A (ρ x)) :
    Event V Z A (fun z => ∀ x, ρ x z) := by
  have e := a.every (L₀:=fun i => ρ (Point.read G i)) h
    (fun i t => d (DG.read i) t) (fun _ _ => u _)
  exact e.congr fun _ _ => ⟨fun r x => by simpa only [Point.read_v] using r x.v x.mem,fun r _ _ => r _⟩

abbrev Inputs (G H : GroupCode V) := cross V G.carrier H.carrier
def atCell (D : GroupCode V) (f : V.obj) (x : Point G) (y : Point H) :=
  Point.read D (V.ev f (V.ordered x.v y.v))

theorem cellD (D : GroupCode V) {f : 𝒳 → V.obj} {x : 𝒳 → Point G} {y : 𝒳 → Point H}
    (b : DF 𝒞 f) (i : DG 𝒞 x) (j : DG 𝒞 y) :
    DG 𝒞 (fun t => atCell D (f t) (x t) (y t)) :=
  DG.read (b.ev (i.val.ordered j.val))

def Linear (G H D : GroupCode V) (f : V.obj) :=
  (∀ (x y : Point G) (z : Point H), atCell D f (x*y) z = atCell D f x z * atCell D f y z) ∧
    ∀ (x : Point G) (y z : Point H), atCell D f x (y*z) = atCell D f x y * atCell D f x z

theorem linearD (G H D : GroupCode V) : Predicate V (Linear G H D) := by
  unfold Predicate Linear
  apply DP.both
  all_goals
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply IU16410.DP.eqG
    · apply cellD D (DF.input V).up.up.up <;> first | apply DG.mul <;> apply DG.read | apply DG.read
      all_goals first | exact DF.here1 | exact DF.here2 | exact DF.here _
    apply DG.mul <;> apply cellD D (DF.input V).up.up.up <;> apply DG.read
    all_goals first | exact DF.here1 | exact DF.here2 | exact DF.here _
end Palette
end Interval
end IU1636.Relative
