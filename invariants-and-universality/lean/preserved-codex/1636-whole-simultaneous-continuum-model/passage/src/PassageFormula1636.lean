import PassageRestricted1636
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
namespace Passage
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
open Signs (turn swap read_swap Alternating)
open Heisenberg (before)
variable {f : V.obj} {W : Signs.Operator C B}
open Signs (Follows)
open Cosets (Restriction)
open Expand (Letters lettersD)
open Stitch (Late)
variable {ρ₀ : Point G → Prop} {p : Restriction ρ₀ H}

theorem regionD {X : 𝒳 → V.obj} {n : 𝒳 → V.N} {x : 𝒳 → Point C.H}
    (d : DF 𝒞 X) (a : DN 𝒞 n) (b : DG 𝒞 x) :
    DP 𝒞 (fun z => Letters C (X z) (n z) (x z)) := by
  apply DP.allN
  apply DP.imp (DP.leN (DN.read (DF.here _)) a.up)
  exact IU16410.DP.inG (C.df b.up (DN.read (DF.here _))) d.up

theorem savedD {t : 𝒳 → V.obj} (G D : GroupCode V) (a : DF 𝒞 t) :
    DF 𝒞 (fun z => save (act G D (t z))) :=
  vectorsDF (φ:=fun z i => (act G D (t z) (Point.read G i)).v)
    (fun _ {_ _ _} i => (actD (DF.const _ _) (DG.read i)).val)
    (actD a.up.up (DG.read (DF.here _))).val

theorem localD {X t : 𝒳 → V.obj} (W : Signs.Operator C B) (d : Internal φ)
    (u : DF 𝒞 X) (a : DF 𝒞 t) : DP 𝒞 (fun z => Local W n (X z) φ (act C.H D (t z))) := by
  apply DP.both (Expand.prefixD _ _ _ a)
  apply DP.both
  · apply IU16410.DP.allG
    apply DP.imp (regionD u.up (DN.const _ _) (DG.read (DF.here _)))
    exact IU16410.DP.eqG (W.df (savedD _ _ a.up) (DN.const _ _) (DG.read (DF.here _)))
      (d (DG.read (DF.here _)))
  apply DP.allN
  apply DP.imp (DP.leN (DN.read (DF.here _)) (DN.const _ _))
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (regionD u.up.up.up.up (DN.const _ _) (DG.read DF.here2))
  apply DP.imp (regionD u.up.up.up.up (DN.const _ _) (DG.read DF.here1))
  apply DP.imp (regionD u.up.up.up.up (DN.const _ _) (DG.read (DF.here _)))
  apply DP.imp (Signs.tripleD (DN.read DF.here3) (DG.read DF.here2) (DG.read DF.here1)
    (DG.read (DF.here _)))
  exact IU16410.DP.eqG (actD a.up.up.up.up (DG.read (DF.here _)))
    ((actD a.up.up.up.up (DG.read DF.here2)).mul (actD a.up.up.up.up (DG.read DF.here1)))

end Passage
end Interval
end IU1636.Relative
