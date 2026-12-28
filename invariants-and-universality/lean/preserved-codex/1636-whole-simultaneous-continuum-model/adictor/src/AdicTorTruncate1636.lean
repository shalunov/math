import AdicTorLevel1636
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
namespace AdicTor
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)

variable (L : Completion F P₁) (d : Data P₁)

def trunc (x : Point L.H) (i n : V.N) :=
  let z := L.val x (depth F i n)
  z * (power (d.roots.get (F.val i * n) (power z n)) (F.val i))⁻¹

theorem truncD {x : 𝒳 → Point L.H} {u v : 𝒳 → V.N}
    (a : DG 𝒞 x) (b : DN 𝒞 u) (c : DN 𝒞 v) :
    DG 𝒞 (fun t => trunc L d (x t) (u t) (v t)) := by
  have z := L.df a (depthD F b c)
  exact z.mul (internal_power (d.roots.df ((F.df b).mul c) (internal_power z c)) (F.df b)).inv

theorem trunc_plot {x : V.obj → Point L.H} (a : Family V Z A) (h : Sample L.Q Z A x)
    (i n : V.N) : Sample P₁ Z A (fun t => trunc L d (x t) i n) := by
  have z := L.plot a h (depth F i n)
  exact d.law.mul a z (d.law.inv a (Heisenberg.powers_measurable d.law a
    (d.root_plot (F.val i*n) a (Heisenberg.powers_measurable d.law a z n)) (F.val i)))

theorem trunc_mod (x : Point L.H) (i n : V.N) :
    Cong (F.val i) (L.val x i) (trunc L d x i n) := by
  apply Cong.trans d.abelian (later L d.abelian x
    (show i ≤ depth F i n from le_add_of_nonneg_right (F.val i*n).nonneg))
  let z := L.val x (depth F i n)
  let t := d.roots.get (F.val i*n) (power z n)
  change Cong _ z (z * (power t (F.val i))⁻¹)
  exact ⟨t,by rw [mul_inv_rev,inv_inv,←mul_assoc,d.abelian z, mul_inv_cancel_right]⟩

theorem trunc_power (x : Point L.H) (i : V.N) (p : 0 < n) (h : power x n = 1) :
    power (trunc L d x i n) n = 1 := by
  have a := L.pow x n (depth F i n)
  rw [h] at a
  have b := Cong.down (enough F i p) (Cong.trans d.abelian a.symm (L.one _))
  unfold Cong at b
  rw [inv_one,mul_one] at b
  dsimp only [trunc]
  rw [prod (d.abelian _ _),Exponents.inv,←Exponents.mul,d.roots.exactAt _ _ b,mul_inv_cancel]

end AdicTor
end Interval
end IU1636.Relative
