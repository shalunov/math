import AdicTorAddition1636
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

variable {r : Restriction (Tor (G:=L.H)) H}

theorem borel (E : Result L d w r) (u : Regular B L.Q r.val) (b : w.Borel P₁ P₁ R) :
    (bilinear E).Borel B B R := by
  intro Z A x y a h k
  refine ⟨fun t => (E.df (h.dg t) (k.dg t)).val,fun _ _ => Point.mem _,?_⟩
  intro i s
  let P (j t) := power (r.val (x t)) (F.val (N.read V j)) = 1 ∧
    power (r.val (y t)) (F.val (N.read V j)) = 1 ∧
    V.mem i (R.put (readAt L d w (r.val (x t)) (r.val (y t)) (N.read V j)).v)
  have f := u a h
  have g := u a k
  have v := a.some (L₀:=P) (V.refl_bound V.omega) (by
    intro _ _ _ _ j t
    exact (IU16410.DP.eqG (internal_power (f.dg t) (F.df (DN.read j))) (DG.const _ _)).both
      ((IU16410.DP.eqG (internal_power (g.dg t) (F.df (DN.read j))) (DG.const _ _)).both
        (DP.mem (DF.const _ _) (R.encode (readD L d w (f.dg t) (g.dg t) (DN.read j)).val))))
    (fun _ _ => a.both (Heisenberg.power_test L.law a f _)
      (a.both (Heisenberg.power_test L.law a g _)
        ((b a (trunc_plot L d a f _ _) (trunc_plot L d a g _ _)).2.2 i s)))
  apply v.congr
  intro t _
  change _ ↔ V.mem i (R.put (E.val (x t) (y t)).v)
  constructor
  · rintro ⟨j,_,l,m,o⟩
    rw [E.fixed _ _ _ l m]
    exact o
  intro o
  obtain ⟨n,l,m⟩ := Late.now (Late.both (killed F (r.mem (x t))) (killed F (r.mem (y t))))
  rw [E.fixed _ _ _ l m] at o
  exact ⟨_,n.nat,by unfold P;rw [N.read_val];exact ⟨l,m,o⟩⟩

end AdicTor
end Interval
end IU1636.Relative
