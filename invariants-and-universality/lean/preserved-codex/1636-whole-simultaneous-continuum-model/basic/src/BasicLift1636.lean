import BasicPrescribed1636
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
namespace Basic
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

theorem lift_bounded (g : Abelian G) (h : Abelian H) (u : 0 < n) (e : Exponent H n)
    (f : Formula R) (b : Plane R) (a : ∀ x, Defined R x)
    {S : Point G → Point H → Prop} (j : Prescription S) (z : Stitch.Below S R) :
    ∃ p : Arrow G H, (∀ x y, S x y → p.val x = y) ∧ ∀ x, R x (p.val x) := by
  obtain ⟨t,k⟩ := extend_bounded g u e j
  let F (x : Point G) (y : Point H) := R x (t.val x * y)
  have l : Formula F := fun x y => f x ((t.df x).mul y)
  have m : Plane F := by
    let _ : CommGroup (Point H) := { (inferInstance : _root_.Group (Point H)) with mul_comm := h }
    unfold F
    refine ⟨by simp only [t.one,mul_one];exact b.1,?_,?_⟩
    · intro x r y s i j
      rw [t.times,show t.val x*t.val y*(r*s) = t.val x*r*(t.val y*s) by ac_rfl]
      exact b.2.1 _ _ _ _ i j
    intro x y i
    rw [t.inverse,h,←mul_inv_rev]
    exact b.2.2 _ _ i
  have d (x) : Defined F x := by
    obtain ⟨y,i⟩ := a x
    exact ⟨(t.val x)⁻¹*y,by unfold F;rw [mul_inv_cancel_left];exact i⟩
  have w (x) (r : Tor x) : F x 1 := by
    obtain ⟨y,i⟩ := j.defined _ r
    unfold F
    rw [mul_one,k _ _ i]
    exact z _ _ i
  obtain ⟨p,v,o⟩ := lift_zero g h u e l m d w
  let q : Arrow G H :=
    ⟨fun x => t.val x * p.val x,fun x => (t.df x).mul (p.df x),by
      intro x y
      simp only [t.times,p.times]
      rw [mul_assoc,mul_assoc,←mul_assoc (t.val y),h (t.val y),mul_assoc]⟩
  refine ⟨q,?_,o⟩
  intro x y i
  change t.val x * p.val x = y
  rw [v _ (j.only _ _ i),mul_one,k _ _ i]
end Basic
end Interval
end IU1636.Relative
