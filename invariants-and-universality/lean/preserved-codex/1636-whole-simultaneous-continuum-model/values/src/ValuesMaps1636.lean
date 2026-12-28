import ValuesFaithful1636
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
namespace Values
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
open BorelFunctions (Roots)
open Heisenberg (Twist null row col both projections row_eq col_eq)
open Closure (Receives Supplies)
variable {L : Rational.Line V} {E : Circle V}
variable {S : Sparse.Sum L.H (V.power V.omega)} {B : Sparse.Sum E.G (V.power V.omega)}
variable {D : GroupCode V} {R : Presentation V D.carrier}
open FiniteForm (Axis Form Word Aligned Input Labels Triple run feed)
variable {O : Output V} {J : Engine O} {A₀ : Cube J.C.H V.omega}

variable (C : Cube G V.omega) (n : V.N) (L : Label G X M n.next.val)
def imageAt (i x : V.obj) :=
  rowOf C n (repeatAt V n.next.val (V.ev L.slots i)) (V.ev L.tag i) x

theorem imageD {i x : 𝒳 → V.obj} (a : DF 𝒞 i) (b : DF 𝒞 x) :
    DG 𝒞 (fun z => imageAt C n L (i z) (x z)) :=
  rowD C n (repeatD _ ((DF.const _ _).ev a)) ((DF.const _ _).ev a) b

theorem image_inj (a : V.mem i n.next.val) (u : V.mem x (V.ev X i)) (v : V.mem y (V.ev X i))
    (h : imageAt C n L i x = imageAt C n L i y) : x=y :=
  row_inj C n _ (L.mark _ a).1 (L.inj _ a) u v h

theorem image_mul (a : V.mem i n.next.val) (u : V.mem x (V.ev X i)) (v : V.mem y (V.ev X i)) :
    imageAt C n L i (V.ev (V.ev M i) (V.ordered x y)) =
      imageAt C n L i x * imageAt C n L i y := by
  apply row_times C n _ _ (L.mark _ a) u v
  intro j t
  rw [at_repeat _ t]
  exact L.main _ a

theorem image_read (i : V.N) (x : V.obj) (a : i ≤ n) :
    atN C (imageAt C n L i.val x) i = Point.read G (V.ev (V.ev L.slots i.val) x) := by
  have t : V.mem i.val n.next.val := N.lt_next_iff.mpr a
  rw [atN,imageAt,at_row _ n _ _ i.nat,key,ite_eq_left t,at_repeat _ t]

end Values
end Interval
end IU1636.Relative
