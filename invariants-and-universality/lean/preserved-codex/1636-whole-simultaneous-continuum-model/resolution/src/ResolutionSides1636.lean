import ResolutionPlot1636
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
namespace Resolution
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
variable {R : Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}

open BorelFunctions (Indexed)
namespace Choice
variable (c : Choice R G) (g : Abelian G) (l : Law P₁)
    (b : Y'.eval.Borel P₄ P₆ P₁) (u : w.Borel P₁ P₁ p')

def firstSide : Indexed (Charts.pair P₄ P₄) p' R.K R.F where
  val i k x := c.val Y' w (Heisenberg.right Y'.H i) (Y'.eval.val (Heisenberg.left Y'.H i) k) x
  df i k x := c.df_val _ _ (rightD i) (Y'.eval.df (leftD i) k) x
  borel k x := fun a e => c.fixed l b u a (b a (Law.read (Charts.fst _ _ a e))
    (show Sample P₆ _ _ (fun _ => k) from P₆.const a k.mem)) (Law.read (Charts.snd _ _ a e)) x
  left i _ k m x := by
    rw [Y'.eval.right]
    exact (c.mixed Y' w g _).left _ _ _
  right i _ k x y := (c.mixed Y' w g _).right _ _ _

def lastSide : Indexed (Charts.pair P₄ P₄) p' R.F R.K where
  val i x k := c.val Y' (Rational.flip w) (Heisenberg.left Y'.H i)
    (Y'.eval.val (Heisenberg.right Y'.H i) k) x
  df i x k := c.df_val _ _ (leftD i) (Y'.eval.df (rightD i) k) x
  borel k x := fun a e => c.fixed (w:=Rational.flip w) l b (fun a s t => u a t s) a
    (b a (Law.read (Charts.snd _ _ a e)) (show Sample P₆ _ _ (fun _ => x) from P₆.const a x.mem))
    (Law.read (Charts.fst _ _ a e)) k
  left i _ x y k := (c.mixed Y' (Rational.flip w) g _).right _ _ _
  right i _ x k m := by
    rw [Y'.eval.right]
    exact (c.mixed Y' (Rational.flip w) g _).left _ _ _

theorem sides (i : V.obj) (x y : Point R.K) :
    (c.firstSide g l b u).val i x (R.r.val y) =
    (c.lastSide g l b u).val i (R.r.val x) y := by
  simp only [firstSide,lastSide,Choice.back]
  rfl
end Choice
end Resolution
end Interval
end IU1636.Relative
