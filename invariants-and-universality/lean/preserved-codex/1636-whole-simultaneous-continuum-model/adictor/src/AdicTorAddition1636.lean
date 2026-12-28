import AdicTorEvaluate1636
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

variable (L : Completion F P₁) (d : Data P₁)

theorem trunc_add (x y : Point L.H) (i : V.N) :
    Cong (F.val i) (trunc L d (x*y) i (F.val i))
      (trunc L d x i (F.val i) * trunc L d y i (F.val i)) :=
  Cong.trans d.abelian (trunc_mod L d _ _ _).symm (Cong.trans d.abelian (L.times _ _ _)
    (Cong.times d.abelian (trunc_mod L d _ _ _) (trunc_mod L d _ _ _)))

variable {L : Completion F P₁} {d : Data P₁}
variable {r : Restriction (Tor (G:=L.H)) H}

def bilinear (E : Result L d w r) : Bilinear H H D where
  val := E.val
  df a b := E.df a b
  left := by
    intro x y z
    obtain ⟨i,u,v,t⟩ := Late.now (Late.both (killed F (r.mem x))
      (Late.both (killed F (r.mem y)) (killed F (r.mem z))))
    have k : power (r.val (x*y)) (F.val i) = 1 := by
      rw [r.times,prod (L.swap _ _),u,v,one_mul]
    rw [E.fixed _ _ i k t,E.fixed _ _ i u t,E.fixed _ _ i v t,r.times]
    unfold readAt
    rw [change_left w (trunc_add L d _ _ _) (trunc_power L d _ _ (F.pos _) t),w.left]
  right := by
    intro x y z
    obtain ⟨i,u,v,t⟩ := Late.now (Late.both (killed F (r.mem x))
      (Late.both (killed F (r.mem y)) (killed F (r.mem z))))
    have k : power (r.val (y*z)) (F.val i) = 1 := by
      rw [r.times,prod (L.swap _ _),v,t,one_mul]
    rw [E.fixed _ _ i u k,E.fixed _ _ i u v,E.fixed _ _ i u t,r.times]
    unfold readAt
    rw [change_right w (trunc_power L d _ _ (F.pos _) u) (trunc_add L d _ _ _),w.right]

end AdicTor
end Interval
end IU1636.Relative
