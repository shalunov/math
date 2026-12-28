import SpreadChart1636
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
namespace Spread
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
open AdicTor (Base)
open Rational (Dual)
open Resolution (Cover)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H}
open Resolution (Integers)
open Heisenberg (powers_measurable)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {Q : Cosets.Quot (Tor (G:=G)) H}

structure Reading (S : Base F) (E : Cover V) (Y : Dual E.K S.H) where
  P : Presentation V E.K.carrier
  Q : Presentation V E.F.carrier
  R : Presentation V Y.H.carrier
  chart : DualChart Y P S.U R
  value : Bilinear Y.H E.F S.L.H
  borel : value.Borel R Q S.L.Q
  agree : ∀ x y, value.val x (E.r.val y) = S.r.val (Y.eval.val x y)
  choose : Point S.L.H → Point Y.H
  df : Internal choose
  regular : Regular S.L.Q R choose
  repair : ∀ x, Tor (x * (value.val (choose x) (E.q.sectionAt E.L.mark))⁻¹)

theorem reading (S : Base F) (E : Cover V) (Y : Dual E.K S.H) :
    Nonempty (Reading S E Y) := by
  obtain ⟨P⟩ := Palette.present E.count E.K.unit_mem
  obtain ⟨Q⟩ := Palette.present E.small E.F.unit_mem
  obtain ⟨R,c⟩ := dual_chart Y P E.count S.law
  obtain ⟨w,b,z,u⟩ := AdicRoot.interpolate S E Y Q c.borel
  obtain ⟨T⟩ := sections S E
  obtain ⟨f,d,a⟩ := letters S E Y T
  refine ⟨⟨P,Q,R,c,w,b,z,f,fun x => d x,?_,?_⟩⟩
  · intro Z A x h k
    apply c.test (fun t => (d (k.dg t)).val)
    intro y
    apply S.induced.mpr
    simp only [a]
    exact T.regular _ h k
  intro x
  have i := u (f x) (T.T.hom x) (fun y => (a x y).symm)
  rw [i]
  exact T.mark _

end Spread
end Interval
end IU1636.Relative
