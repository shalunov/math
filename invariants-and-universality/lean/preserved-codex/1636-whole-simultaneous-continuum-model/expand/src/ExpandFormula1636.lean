import ExpandPreserve1636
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
namespace Expand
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
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}

theorem prefixD {t : 𝒳 → V.obj} (C : Cube G V.omega) (D : GroupCode V) (n : V.N)
    (d : DF 𝒞 t) : DP 𝒞 (fun z => Prefix C n (act C.H D (t z))) := by
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  refine DP.imp ?_ (IU16410.DP.eqG (actD d.up.up (DG.read DF.here1))
    (actD d.up.up (DG.read (DF.here _))))
  apply DP.allN
  apply DP.imp (DP.leN (DN.read (DF.here _)) (DN.const _ _))
  exact IU16410.DP.eqG (C.df (DG.read DF.here2) (DN.read (DF.here _)))
    (C.df (DG.read DF.here1) (DN.read (DF.here _)))

theorem slotD {t : 𝒳 → V.obj} {i : 𝒳 → V.N} (C : Cube G V.omega) (D : GroupCode V) (n : V.N)
    (d : DF 𝒞 t) (b : DN 𝒞 i) : DP 𝒞 (fun z => Slot C n (i z) (act C.H D (t z))) := by
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (Signs.tripleD b.up.up.up (DG.read DF.here2) (DG.read DF.here1) (DG.read (DF.here _)))
  exact IU16410.DP.eqG (actD d.up.up.up (DG.read (DF.here _)))
    ((actD d.up.up.up (DG.read DF.here2)).mul (actD d.up.up.up (DG.read DF.here1)))

theorem allowedD {t : 𝒳 → V.obj} (C : Cube G V.omega) (D : GroupCode V) (n : V.N)
    (d : DF 𝒞 t) : DP 𝒞 (fun z => Allowed C n (act C.H D (t z))) := by
  apply DP.allN
  apply DP.imp (DP.leN (DN.read (DF.here _)) (DN.const _ _))
  apply IU16410.DP.allG
  apply DP.allN
  apply DP.imp (IU16410.DP.eqG (internal_power
    (C.df (DG.read DF.here1) (DN.read DF.here2)) (DN.read (DF.here _))) (DG.const _ _))
  exact IU16410.DP.eqG (internal_power (actD d.up.up.up (DG.read DF.here1))
    (DN.read (DF.here _))) (DG.const _ _)

theorem lettersD {x : 𝒳 → Point C.H} (d : DG 𝒞 x) : DP 𝒞 (fun z => Letters C I n (x z)) := by
  apply DP.allN
  exact (DP.leN (DN.read (DF.here _)) (DN.const _ _)).imp
    (partD G I (C.df d.up (DN.read (DF.here _))))

theorem activeD {t : 𝒳 → V.obj} {k : 𝒳 → V.N} (d : DF 𝒞 t) (b : DN 𝒞 k) (h : Internal φ) :
    DP 𝒞 (fun z => Active C I n (k z) φ (act C.H D (t z))) := by
  apply DP.both (prefixD _ _ _ d)
  apply DP.both (allowedD _ _ _ d)
  apply DP.both
  · apply DP.allN
    exact (DP.ltN (DN.read (DF.here _)) b.up).imp (slotD C D n d.up (DN.read (DF.here _)))
  apply IU16410.DP.allG
  exact (lettersD (DG.read (DF.here _))).imp
    (IU16410.DP.eqG (actD d.up (DG.read (DF.here _))) (h (DG.read (DF.here _))))

end Expand
end Interval
end IU1636.Relative
