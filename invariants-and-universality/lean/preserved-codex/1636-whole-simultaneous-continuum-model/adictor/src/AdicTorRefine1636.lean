import AdicTorTruncate1636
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

theorem kills (q : Arrow G D) (h : ∀ x, power (q.val x) n = 1) (a : Cong n x y) :
    q.val x = q.val y := by
  obtain ⟨z,e⟩ := a
  apply mul_inv_eq_one.mp
  rw [←q.inverse,←q.times,←e,q.pow,h]

theorem change_left {y : Point H} (v : Bilinear G H D)
    (a : Cong n x z) (b : power y n = 1) : v.val x y = v.val z y := by
  apply kills (Residue.left v y) _ a
  intro u
  change power ((Residue.right v u).val y) n = 1
  rw [←Arrow.pow,b,Arrow.one]

theorem change_right {y y' : Point H} (v : Bilinear G H D)
    (a : power x n = 1) (b : Cong n y y') : v.val x y = v.val x y' := by
  apply kills (Residue.right v x) _ b
  intro u
  change power ((Residue.left v u).val x) n = 1
  rw [←Arrow.pow,a,Arrow.one]

variable (L : Completion F P₁) (d : Data P₁) (w : Bilinear G G D)

def readAt (x y : Point L.H) (i : V.N) :=
  w.val (trunc L d x i (F.val i)) (trunc L d y i (F.val i))

theorem refine_trunc (x : Point L.H) (m n : V.N) (e : i ≤ j) :
    Cong (F.val i) (trunc L d x i m) (trunc L d x j n) :=
  Cong.trans d.abelian (trunc_mod L d _ _ _).symm
    (Cong.trans d.abelian (later L d.abelian x e) (Cong.down (divides F e) (trunc_mod L d _ _ _)))

theorem stable (x y : Point L.H) (a : power x (F.val i) = 1) (b : power y (F.val i) = 1)
    (e : i ≤ j) : readAt L d w x y i = readAt L d w x y j := by
  unfold readAt
  have u := trunc_power L d x i (F.pos _) a
  have v := trunc_power L d y j (F.pos _) b
  have t := trunc_power L d x j (F.pos _) (killed_later F a e)
  exact (change_right w u (refine_trunc L d y _ (F.val i) e)).trans
    ((change_left w (refine_trunc L d x _ _ e) v).trans
      (change_right w t (refine_trunc L d y _ _ (le_refl j))))

end AdicTor
end Interval
end IU1636.Relative
