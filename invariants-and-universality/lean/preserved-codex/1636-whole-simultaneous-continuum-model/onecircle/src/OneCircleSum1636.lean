import OneCircleDecoder1636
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
namespace OneCircle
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
variable {L : Dual G H}
variable {B : Sparse.Sum G I} {F₁ : Sparse.Sum D I} {E : Entries G D}
  {Y₁ : Dual G B.H} {O₁ : Fold.Operator F₁}
variable {P₀ : Presentation V I} {Q₀ : Presentation V B.H.carrier}
  {R₀ : Presentation V F₁.H.carrier} {U₀ : Presentation V Y₁.H.carrier}

variable (E : Entries G D) (B : Sparse.Sum G I) (O₁ : Fold.Operator F₁)
  (Y₁ : Dual G B.H)

theorem rowD (i : V.obj) : Coefficients (E.val i) := fun j x => E.df (DF.const _ _) j x
theorem linear (i : V.obj) : Preserves I (E.val i) := fun j _ => E.linear i j

def row (i : V.obj) : Arrow B.H D :=
  Fold.lift B O₁ (rowD E i) (linear E i)

theorem at_row (u : V.mem j I) (i : V.obj) (x : Point G) :
    (row E B O₁ i).val (B.atom j x) = E.val i j x :=
  Fold.atom B O₁ (rowD E i) (linear E i) u x

theorem valueD {i : 𝒳 → V.obj} {y : 𝒳 → Point B.H} (a : DF 𝒞 i) (b : DG 𝒞 y) :
    DG 𝒞 (fun z => (row E B O₁ (i z)).val (y z)) :=
  O₁.df (routeD B F₁ (Φ:=fun z => E.val (i z)) (fun _ => rowD E _) b
    (fun j v => E.df a.up.up j v))

def along (y : Point Y₁.H) (i : V.obj) (x : Point G) :=
  (row E B O₁ i).val (Y₁.eval.val y x)

theorem alongD (y : Point Y₁.H) : Coefficients (along E B O₁ Y₁ y) :=
  fun i x => valueD _ _ _ i (Y₁.eval.df (DG.const _ _) x)

theorem along_linear (y : Point Y₁.H) : Preserves I (along E B O₁ Y₁ y) :=
  fun i _ x z => by rw [along,Y₁.eval.right,Arrow.times];rfl

def tensor : Bilinear B.H Y₁.H D where
  val x y := Fold.apply B O₁ (along E B O₁ Y₁ y) x
  df := by
    intro _ _ _ y p q
    exact O₁.df (routeD B F₁ (Φ:=fun z => along E B O₁ Y₁ (y z)) (fun _ => alongD _ _ _ _ _) p
      (fun i x => valueD _ _ _ i (Y₁.eval.df q.up.up x)))
  left := fun _ _ z => addition _ _ (alongD _ _ _ _ z) (along_linear _ _ _ _ z) _ _
  right := fun x y z => distribute _ _ (alongD E B O₁ Y₁ y) (along_linear _ _ _ _ y)
    (alongD E B O₁ Y₁ z) (along_linear _ _ _ _ z) (alongD E B O₁ Y₁ _) (along_linear _ _ _ _ _)
    (fun _ _ _ => by rw [along,Y₁.eval.left,Arrow.times];rfl) x

theorem entry (a : V.mem i I) (x : Point G) (y : Point Y₁.H) :
    (tensor E B O₁ Y₁).val (B.atom i x) y = (row E B O₁ i).val (Y₁.eval.val y x) :=
  Fold.atom B O₁ (alongD _ _ _ _ y) (along_linear _ _ _ _ y) a x
end OneCircle
end Interval
end IU1636.Relative
