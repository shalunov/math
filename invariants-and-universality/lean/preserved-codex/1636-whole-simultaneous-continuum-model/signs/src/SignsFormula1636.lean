import SignsBorel1636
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
namespace Signs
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

theorem tripleD {i : 𝒳 → V.N} {x y z : 𝒳 → Point C.H}
    (b : DN 𝒞 i) (u : DG 𝒞 x) (v : DG 𝒞 y) (w : DG 𝒞 z) :
    DP 𝒞 (fun t => Triple C n (i t) (x t) (y t) (z t)) := by
  apply DP.both (IU16410.DP.eqG (C.df w b) ((C.df u b).mul (C.df v b)))
  apply DP.allN
  apply DP.imp (DP.leN (DN.read (DF.here _)) (DN.const _ _))
  apply DP.imp (DP.eqN (DN.read (DF.here _)) b.up).neg
  exact (IU16410.DP.eqG (C.df u.up (DN.read (DF.here _)))
    (C.df v.up (DN.read (DF.here _)))).both
    (IU16410.DP.eqG (C.df u.up (DN.read (DF.here _))) (C.df w.up (DN.read (DF.here _))))

theorem linearD {t : 𝒳 → V.obj} (C : Cube G V.omega) (D : GroupCode V) (n : V.N)
    (d : DF 𝒞 t) : DP 𝒞 (fun z => Linear C n (act C.H D (t z))) := by
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    refine DP.imp ?_ (IU16410.DP.eqG (actD d.up.up (DG.read DF.here1))
      (actD d.up.up (DG.read (DF.here _))))
    apply DP.allN
    apply DP.imp (DP.leN (DN.read (DF.here _)) (DN.const _ _))
    exact IU16410.DP.eqG (C.df (DG.read DF.here2) (DN.read (DF.here _)))
      (C.df (DG.read DF.here1) (DN.read (DF.here _)))
  apply DP.allN
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (DP.leN (DN.read DF.here3) (DN.const _ _))
  apply DP.imp (tripleD (DN.read DF.here3) (DG.read DF.here2) (DG.read DF.here1)
    (DG.read (DF.here _)))
  exact IU16410.DP.eqG (actD d.up.up.up.up (DG.read (DF.here _)))
    ((actD d.up.up.up.up (DG.read DF.here2)).mul (actD d.up.up.up.up (DG.read DF.here1)))

theorem alternatingD {t : 𝒳 → V.obj} {r : 𝒳 → V.N} (C : Cube G V.omega) (D : GroupCode V)
    (b : DN 𝒞 r) (d : DF 𝒞 t) :
    DP 𝒞 (fun z => Alternating C (r z) (act C.H D (t z))) := by
  apply IU16410.DP.allG
  apply DP.allN
  apply DP.allN
  apply DP.imp (DP.ltN (DN.read DF.here1) (DN.read (DF.here _)))
  apply DP.imp (DP.ltN (DN.read (DF.here _)) b.up.up.up)
  apply DP.imp (IU16410.DP.eqG (C.df (DG.read DF.here2) (DN.read DF.here1))
    (C.df (DG.read DF.here2) (DN.read (DF.here _))))
  exact IU16410.DP.eqG (actD d.up.up.up (DG.read DF.here2)) (DG.const _ _)

end Signs
end Interval
end IU1636.Relative
