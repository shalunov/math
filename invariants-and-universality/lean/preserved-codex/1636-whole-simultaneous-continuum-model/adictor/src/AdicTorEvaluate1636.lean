import AdicTorRefine1636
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

variable (L : Completion F P₁) (d : Data P₁) (w : Bilinear G G D)

theorem readD {x y : 𝒳 → Point L.H} {i : 𝒳 → V.N}
    (a : DG 𝒞 x) (b : DG 𝒞 y) (c : DN 𝒞 i) :
    DG 𝒞 (fun t => readAt L d w (x t) (y t) (i t)) :=
  w.df (truncD L d a c (F.df c)) (truncD L d b c (F.df c))

structure Result (r : Restriction (Tor (G:=L.H)) H) where
  val : Point H → Point H → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x y : 𝒳 → Point H}, DG 𝒞 x → DG 𝒞 y →
    DG 𝒞 (fun t => val (x t) (y t))
  fixed : ∀ x y i, power (r.val x) (F.val i) = 1 → power (r.val y) (F.val i) = 1 →
    val x y = readAt L d w (r.val x) (r.val y) i

theorem evaluate (r : Restriction (Tor (G:=L.H)) H) :
    Nonempty (Result L d w r) := by
  let P (x y : Point H) (i : V.N) := power (r.val x) (F.val i) = 1 ∧
    power (r.val y) (F.val i) = 1
  obtain ⟨o,c⟩ := V.defineRel (cross V H.carrier H.carrier) V.omega
    (fun t n => P (Point.read H (π₀ V t)) (Point.read H (π₁ V t)) (N.read V n)) (by
      apply DP.both
      · exact IU16410.DP.eqG (internal_power (r.df (DG.read (fieldDF V false DF.here1)))
          (F.df (DN.read (DF.here _)))) (DG.const _ _)
      exact IU16410.DP.eqG (internal_power (r.df (DG.read (fieldDF V true DF.here1)))
        (F.df (DN.read (DF.here _)))) (DG.const _ _))
  obtain ⟨f,m,e⟩ := select c (fun t _ => by
    obtain ⟨n,h⟩ := Late.now (Late.both (killed F (r.mem (Point.read H (π₀ V t))))
      (killed F (r.mem (Point.read H (π₁ V t)))))
    exact ⟨_,n.nat,by rw [N.read_val];exact h⟩)
  let k (x y : Point H) := N.read V (V.ev f (V.ordered x.v y.v))
  refine ⟨⟨fun x y => readAt L d w (r.val x) (r.val y) (k x y),
    fun x y => readD L d w (r.df x) (r.df y) (DN.read ((DF.const _ _).ev
      (DF.ordered x.val y.val))),?_⟩⟩
  intro x y i a b
  have t := pair_mem x.mem y.mem
  have u : P x y (k x y) := by
    unfold k
    rw [ev_map m t]
    simpa only [π₀_pair,π₁_pair,Point.read_v] using e _ t
  rcases le_total (k x y) i with h|h
  · exact stable L d w _ _ u.1 u.2 h
  exact (stable L d w _ _ a b h).symm

end AdicTor
end Interval
end IU1636.Relative
