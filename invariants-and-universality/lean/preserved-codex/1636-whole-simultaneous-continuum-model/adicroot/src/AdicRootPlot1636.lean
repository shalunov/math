import AdicRootLimit1636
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

namespace Stages
variable (s : Stages L d)

theorem partial_plot {x : V.obj → Point L.H} (a : Family V Z A) (u : Sample L.Q Z A x)
    (n i : V.N) : Sample P₁ Z A (fun t => s.val (x t) n i) := by
  let E (m : V.N) := Signal V Z A P₁.K (fun t => P₁.put (s.val (x t) n m).v)
  have h (m : V.N) (i : E m) : Sample P₁ Z A (fun t => s.val (x t) n m) :=
    ⟨fun t => (s.df (u.dg t) (DN.const _ _) (DN.const _ _)).val,fun _ _ => Point.mem _,i⟩
  apply h
  refine N.ind (P:=E) ?_ ?_ ?_ i
  · unfold E Signal Event
    apply DP.every
    apply DP.imp (by cells1634)
    apply DP.some
    apply DP.both (by cells1634)
    apply DP.every
    apply DP.imp (by cells1634)
    exact (DP.mem (DF.here _) DF.here1).iff (DP.mem DF.here2
      (P₁.encode (s.df (u.dg (DF.here _)) (DN.const _ _)
        (DN.read (DF.input V).up.up.up)).val))
  · unfold E
    simp only [s.zero]
    exact (P₁.const a G.unit_mem).2.2
  intro k r
  unfold E
  simp only [s.next]
  exact (d.law.mul a (correction_plot L d a u _ _) (h _ r)).2.2

theorem lift_plot (n : V.N) : Regular L.Q L.Q (fun x => s.lift x n) := by
  intro Z A x a u
  exact L.limit_plot (φ:=fun t => s.val (x t) n) a
    (fun t => fun i => s.df (DG.const _ _) (DN.const _ _) i)
    (fun t i => s.df (u.dg t) (DN.const _ _) i) (fun _ => s.coherent _ n)
    (fun i => s.partial_plot a u n i)

theorem torsion (a : All G) (x : Point L.H) (h : 0 < n) :
    Tor (x * (power (s.lift x n) n)⁻¹) := by
  have k := TorsionPairs.tor_map (L.diagonal d.abelian) (a (partAt L x n 0))
  have e := s.identity x h
  rw [L.swap] at e
  rw [←show (L.diagonal d.abelian).val (partAt L x n 0) =
    x * (power (s.lift x n) n)⁻¹ by exact (eq_mul_inv_of_mul_eq e)]
  exact k
end Stages

end AdicRoot
end Interval
end IU1636.Relative
