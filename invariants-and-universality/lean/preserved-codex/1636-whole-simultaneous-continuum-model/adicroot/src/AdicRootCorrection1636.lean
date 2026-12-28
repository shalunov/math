import AdicTorUniversal1636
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
namespace AdicRoot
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
open AdicTor (depth depthD enough later divides)

theorem advance (F : Factorial V) (i n : V.N) : depth F i n ≤ depth F i.next n := by
  unfold depth
  rw [F.step]
  exact add_le_add (N.lt_next_iff.mpr (le_refl i)).le
    (mul_le_mul_of_nonneg_right (factor_le (N.pos (N.next_ne _))) n.nonneg)

variable (L : Completion F P₁) (d : Data P₁)

def partAt (x : Point L.H) (n i : V.N) := L.val x (depth F i n)

def diff (x : Point L.H) (n i : V.N) := partAt L x n i.next * (partAt L x n i)⁻¹

def correction (x : Point L.H) (n i : V.N) :=
  power (d.roots.get (F.val i * n) (diff L x n i)) (F.val i)

theorem correctionD {x : 𝒳 → Point L.H} {n i : 𝒳 → V.N} (a : DG 𝒞 x) (b : DN 𝒞 n)
    (c : DN 𝒞 i) : DG 𝒞 (fun t => correction L d (x t) (n t) (i t)) :=
  internal_power (d.roots.df ((F.df c).mul b)
    ((L.df a (depthD F c.next b)).mul (L.df a (depthD F c b)).inv)) (F.df c)

theorem correction_plot {x : V.obj → Point L.H} (a : Family V Z A) (h : Sample L.Q Z A x)
    (n i : V.N) : Sample P₁ Z A (fun t => correction L d (x t) n i) :=
  Heisenberg.powers_measurable d.law a (d.root_plot _ a (d.law.mul a
    (L.plot a h (depth F i.next n)) (d.law.inv a (L.plot a h (depth F i n))))) _

theorem step (x : Point L.H) (p : 0 < n) (i : V.N) :
    power (correction L d x n i) n * partAt L x n i = partAt L x n i.next := by
  have b := Cong.down (enough F i p) (later L d.abelian x (advance F i n)).symm
  change multiples G (F.val i * n) (diff L x n i) at b
  unfold correction
  rw [←Exponents.mul,d.roots.exactAt _ _ b]
  exact inv_mul_cancel_right _ _

end AdicRoot
end Interval
end IU1636.Relative
