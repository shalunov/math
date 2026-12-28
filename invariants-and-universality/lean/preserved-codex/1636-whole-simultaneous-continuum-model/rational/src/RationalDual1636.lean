import RationalFactor1636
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
namespace Rational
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
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}

def Character (L : Cube D G.carrier) (x : Point L.H) := TorsionPairs.Linear G D x.v

theorem subgroup (L : Cube D G.carrier) (d : Abelian D) :
    Cyclic.Group (Character L) := by
  let _ : CommGroup (Point D) := { (inferInstance : _root_.Group (Point D)) with mul_comm := d }
  refine ⟨fun h => TorsionPairs.linD _ _ h.val,?_,?_,?_⟩
  · intro x y
    change L.get 1 (x*y).v = L.get 1 x.v * L.get 1 y.v
    rw [L.one (x*y).mem,L.one x.mem,L.one y.mem,one_mul]
  · intro x y b c z w
    have m : L.get x (z*w).v = L.get x z.v * L.get x w.v := b z w
    have n : L.get y (z*w).v = L.get y z.v * L.get y w.v := c z w
    change L.get (x*y) (z*w).v = L.get (x*y) z.v * L.get (x*y) w.v
    rw [L.times (z*w).mem,L.times z.mem,L.times w.mem,m,n]
    ac_rfl
  intro x b z w
  have m : L.get x (z*w).v = L.get x z.v * L.get x w.v := b z w
  change L.get x⁻¹ (z*w).v = L.get x⁻¹ z.v * L.get x⁻¹ w.v
  rw [L.inverse (z*w).mem,L.inverse z.mem,L.inverse w.mem,m,mul_inv_rev,d]

structure Dual (G D : GroupCode V) where
  E : Cube D G.carrier
  H : GroupCode V
  r : Restriction (Character E) H

theorem dual (G : GroupCode V) (d : Abelian D) : Nonempty (Dual G D) := by
  obtain ⟨E⟩ := cube d G.carrier
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (subgroup E d)
  exact ⟨⟨E,H,r⟩⟩

namespace Dual
variable (L : Dual G D)

theorem swap : Abelian L.H := by
  intro x y
  apply L.r.inj
  rw [L.r.times,L.r.times,L.E.swap]

def eval : Bilinear L.H G D where
  val x y := L.E.get (L.r.val x) y.v
  df x y := L.E.df (L.r.df x) y.val
  left x y z := by rw [L.r.times,L.E.times z.mem]
  right x y z := L.r.mem x y z

theorem ext {x y : Point L.H} (e : ∀ z, L.eval.val x z = L.eval.val y z) : x=y := by
  apply L.r.inj
  exact L.E.ext (fun i a => e ⟨i,a⟩)

theorem chars (p : Arrow G D) : ∃ x, ∀ y, L.eval.val x y = p.val y := by
  obtain ⟨f,m,l,u⟩ := TorsionPairs.encode p
  let t : Point L.E.H := ⟨_,(L.E.carrier _).mpr m⟩
  refine ⟨Point.read L.H t.v,fun y => ?_⟩
  change L.E.get (L.r.val _) _ = _
  rw [L.r.back (x':=t) l]
  exact u y

theorem divisible (g : Abelian G) (c : Clear G) (d : Abelian D) (v : Divisible D) : Divisible L.H := by
  intro n e x
  obtain ⟨p,h⟩ := root g c d v (Residue.right L.eval x) n e
  obtain ⟨z,t⟩ := L.chars p
  refine ⟨z,L.ext (fun y => ?_)⟩
  exact ((Residue.left L.eval y).pow z n).trans
    ((congrArg (fun x => power x n) (t y)).trans (h y))
end Dual
end Rational
end Interval
end IU1636.Relative
