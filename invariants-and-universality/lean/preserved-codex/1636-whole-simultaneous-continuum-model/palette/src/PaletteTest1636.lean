import PaletteValid1636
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
variable {b₁ : V.AtMost G.carrier V.omega} {b₂ : V.AtMost H.carrier V.omega}
variable {space : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier}

theorem count (s : V.AtMost G.carrier V.omega) (b : V.AtMost H.carrier V.omega) :
    V.AtMost (Inputs G H) V.omega :=
  product_low (cross_spec V _ _) (omegaInf V) s b

theorem cell_plot (a : Family V Z A)
    (g : (P₃.array (count b₁ b₂) space).Plot Z A α) (x : Point G) (y : Point H) :
    Sample P₃ Z A (fun z => atCell D' (α z) x y) :=
  Law.read (P₃.project _ _ a g (pair_mem x.mem y.mem))

theorem eq_point (a : Family V Z A) {u v : V.obj → Point G}
    (b : Sample P₁ Z A u) (c : Sample P₁ Z A v) : Event V Z A (fun t => u t = v t) :=
  (P₁.equal_plot a b c).congr fun _ _ => ⟨fun h => Point.ext h,congrArg Point.v⟩

macro "coef1636" d:ident : tactic => `(tactic|
  (intro _ _ _ _ h₁ h₂
   have hu := $d:ident h₂
   have hq := hu.up
   have hr := hq.up
   have hs := h₁.up
   have ht := hs.up
   repeat first
     | apply IU16410.DP.allG
     | apply IU16410.DP.eqG
     | apply cellD
     | apply DG.mul
     | apply DG.const
     | apply DG.read
     | assumption
     | apply DG.up
     | exact $d:ident h₂
     | exact $d:ident h₂.up
     | exact $d:ident h₂.up.up
     | exact h₁.up
     | exact h₁.up.up
     | apply DF.here
     | apply DF.up))

theorem measurable (a : Family V Z A) (l : Law P₃)
    (g : (P₃.array (count b₁ b₂) space).Plot Z A α) :
    Event V Z A (fun t => Linear G H D' (α t)) := by
  have int : InternalFn V α := g.1
  apply a.both
  · apply all_points a b₁
    · coef1636 int
    intro x
    apply all_points a b₁
    · coef1636 int
    intro y
    apply all_points a b₂
    · coef1636 int
    intro z
    exact eq_point a (cell_plot (b₁:=b₁) (b₂:=b₂) a g (x*y) z) (l.mul a (cell_plot (b₁:=b₁) (b₂:=b₂) a g x z) (cell_plot (b₁:=b₁) (b₂:=b₂) a g y z))
  apply all_points a b₁
  · coef1636 int
  intro x
  apply all_points a b₂
  · coef1636 int
  intro y
  apply all_points a b₂
  · coef1636 int
  intro z
  exact eq_point a (cell_plot (b₁:=b₁) (b₂:=b₂) a g x (y*z)) (l.mul a (cell_plot (b₁:=b₁) (b₂:=b₂) a g x y) (cell_plot (b₁:=b₁) (b₂:=b₂) a g x z))
end Palette
end Interval
end IU1636.Relative
