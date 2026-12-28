import NetworkPack1636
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
namespace Network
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
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}

namespace Machine
variable (D : Machine V A b)

abbrev PP := D.T.P.array D.P.small D.B.carrier

theorem law : Law D.PP := Palette.array_law D.B D.P.small D.T.law

def cell (a x w : V.obj) (i : V.N) :=
  D.B.get (Point.read D.B.H (V.ev x i.val)) (child D.P a i.val w)

theorem cellD {a x w : 𝒳 → V.obj} {i : 𝒳 → V.N}
    (p : DF 𝒞 a) (q : DF 𝒞 x) (r : DF 𝒞 w) (l : DN 𝒞 i) :
    DG 𝒞 (fun z => D.cell (a z) (x z) (w z) (i z)) :=
  D.B.df (DG.read (q.ev l)) (D.P.dp (p.ordered l) r)

theorem cells (a x w : V.obj) : SequenceD (D.cell a x w) :=
  fun i => D.cellD (DF.const _ _) (DF.const _ _) (DF.const _ _) i

def row (a x w : V.obj) := assemble D.C (D.cell a x w)

theorem rowD {a x w : 𝒳 → V.obj} (p : DF 𝒞 a) (q : DF 𝒞 x) (r : DF 𝒞 w) :
    DG 𝒞 (fun z => D.row (a z) (x z) (w z)) :=
  assembleD D.C (φ:=fun z => D.cell (a z) (x z) (w z))
    (fun _ => D.cells _ _ _) (fun i => D.cellD p.up.up q.up.up r.up.up i)

def value (a x w : V.obj) := FiniteForm.run D.C D.T.t (D.row a x w) (size V b a)

theorem valueD {a x w : 𝒳 → V.obj} (p : DF 𝒞 a) (q : DF 𝒞 x) (r : DF 𝒞 w) :
    DG 𝒞 (fun z => D.value (a z) (x z) (w z)) :=
  FiniteForm.runD D.C D.T.t (D.rowD p q r) (DN.read ((DF.const _ b).ev p))

theorem values (a x : V.obj) : InternalFn V (fun w => (D.value a x w).v) :=
  fun r => (D.valueD (DF.const _ _) (DF.const _ _) r).val

def out (a x : V.obj) := pack D.B (D.value a x)

theorem outD {a x : 𝒳 → V.obj} (p : DF 𝒞 a) (q : DF 𝒞 x) :
    DG 𝒞 (fun z => D.out (a z) (x z)) :=
  packD D.B (φ:=fun z => D.value (a z) (x z)) (fun _ => D.values _ _)
    (D.valueD p.up.up q.up.up (DF.here _))

theorem out_at (a x : V.obj) (h : V.mem w D.P.W) :
    D.B.get (D.out a x) w = D.value a x w := at_pack D.B (φ:=D.value a x) (D.values _ _) h
end Machine

end Network
end Interval
end IU1636.Relative
