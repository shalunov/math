import ValuesDiagonal1636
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

structure Label (G : GroupCode V) (X M n : V.obj) where
  slots : V.obj
  tag : V.obj
  main : Labels G X M n slots
  mark : Labels G X M n tag
  inj : Network.Faithful V n X tag

variable {h g b c : V.obj}

theorem times (m : Input G X M k) (a : V.mem x X) (b : V.mem y X) :
    Point.read G (V.ev k (V.ev M (V.ordered x y))) =
      Point.read G (V.ev k x) * Point.read G (V.ev k y) := by
  rw [m.2 _ _ a b]
  let u := Point.read G (V.ev k x)
  let v := Point.read G (V.ev k y)
  have r : u.v = _ := Network.read_eq (ev_mem m.1 a)
  have s : v.v = _ := Network.read_eq (ev_mem m.1 b)
  rw [←r,←s,←FiniteForm.atom_product,Point.read_v,Point.read_v,Point.read_v]

variable (C : Cube G V.omega) (n : V.N) (K k : V.obj)
def key (j : V.obj) := if V.mem j n.next.val then V.ev K j else k

theorem keyD {K k j : 𝒳 → V.obj} (a : DF 𝒞 K) (b : DF 𝒞 k) (c : DF 𝒞 j) :
    DF 𝒞 (fun z => key n (K z) (k z) (j z)) :=
  branch (DP.mem c.up (DF.const _ _)) (a.ev c) b

def rowOf (x : V.obj) :=
  Network.pack C (fun j => Point.read G (V.ev (key n K k j) x))

theorem rowD {K k x : 𝒳 → V.obj} (a : DF 𝒞 K) (b : DF 𝒞 k) (c : DF 𝒞 x) :
    DG 𝒞 (fun z => rowOf C n (K z) (k z) (x z)) :=
  Network.packD C (φ:=fun z j => Point.read G (V.ev (key n (K z) (k z) j) (x z)))
    (fun _ {_ _ _} j => (DG.read ((keyD n (DF.const _ _) (DF.const _ _) j).ev (DF.const _ _))).val)
    (DG.read ((keyD n a.up.up b.up.up (DF.here _)).ev c.up.up))

theorem at_row (a : V.mem j V.omega) (x : V.obj) :
    C.get (rowOf C n K k x) j = Point.read G (V.ev (key n K k j) x) :=
  Network.at_pack C (φ:=fun j => Point.read G (V.ev (key n K k j) x))
    (fun i => (DG.read ((keyD n (DF.const _ _) (DF.const _ _) i).ev (DF.const _ _))).val) a

end Values
end Interval
end IU1636.Relative
