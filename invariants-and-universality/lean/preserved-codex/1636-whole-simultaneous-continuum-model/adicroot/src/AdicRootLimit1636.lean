import AdicRootStages1636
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

theorem exactAt (x : Point L.H) (h : 0 < n) (i : V.N) :
    power (s.val x n i) n * partAt L x n 0 = partAt L x n i := by
  refine N.ind (P:=fun j => power (s.val x n j) n * partAt L x n 0 = partAt L x n j)
    ?_ ?_ ?_ i
  · exact IU16410.DP.eqG
      ((internal_power (s.df (DG.const _ _) (DN.const _ _) (DN.read (DF.input V)))
        (DN.const _ _)).mul (DG.const _ _))
      (L.df (DG.const _ _) (depthD F (DN.read (DF.input V)) (DN.const _ _)))
  · rw [s.zero,unit,one_mul]
  intro j p
  rw [s.next,prod (d.abelian _ _),mul_assoc,p,step L d x h j]

theorem coherent (x : Point L.H) (n : V.N) : Coherent F (s.val x n) := by
  intro i
  rw [s.next]
  exact (Cong.shift _ _ _).symm

def lift (x : Point L.H) (n : V.N) := L.limit (s.val x n)

theorem liftD {x : 𝒳 → Point L.H} {n : 𝒳 → V.N} (a : DG 𝒞 x) (b : DN 𝒞 n) :
    DG 𝒞 (fun t => s.lift (x t) (n t)) :=
  L.limitD (φ:=fun t => s.val (x t) (n t))
    (fun _ => fun k => s.df (DG.const _ _) (DN.const _ _) k)
    (fun k => s.df a.up.up b.up.up k)

theorem identity (x : Point L.H) (h : 0 < n) :
    power (s.lift x n) n * (L.diagonal d.abelian).val (partAt L x n 0) = x := by
  apply L.ext
  intro i
  have e : Cong (F.val i) (L.val (s.lift x n) i) (s.val x n i) :=
    L.reduction (φ:=s.val x n) (fun k => s.df (DG.const _ _) (DN.const _ _) k) (s.coherent x n) _
  have p : Cong (F.val i) (power (L.val (s.lift x n) i) n) (power (s.val x n i) n) := by
    obtain ⟨_,q,_⟩ := Residue.quotient d.abelian (F.val i)
    rw [Cong.iff q,q.toArrow.pow,q.toArrow.pow,(Cong.iff q).mp e]
  have a := Cong.times d.abelian (Cong.trans d.abelian (L.pow (s.lift x n) n i) p)
    (L.value d.abelian (partAt L x n 0) i)
  rw [s.exactAt x h i] at a
  exact Cong.trans d.abelian (L.times _ _ _) (Cong.trans d.abelian a
    (later L d.abelian x (show i ≤ depth F i n from
      le_add_of_nonneg_right (F.val i*n).nonneg)).symm)
end Stages

end AdicRoot
end Interval
end IU1636.Relative
