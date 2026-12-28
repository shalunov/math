import EnvelopePartial1636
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
namespace Envelope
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
open Basic Summands
open Heisenberg (Twist null row col both row_eq col_eq)
variable {Z' : Resolution.Integers V} {A' : Alphabet V} {B' : Sparse.Sum H I}

def Cong (n : V.N) (x y : Point G) := multiples G n (x*y⁻¹)

theorem congD {k : 𝒳 → V.N} {a b : 𝒳 → Point G}
    (t : DN 𝒞 k) (u : DG 𝒞 a) (v : DG 𝒞 b) :
    DP 𝒞 (fun s => Cong (k s) (a s) (b s)) := by
  apply IU16410.DP.exG
  exact IU16410.DP.eqG (internal_power (DG.read (DF.here _)) t.up) (u.mul v.inv).up

namespace Cong
theorem iff (q : Cosets.Quot (multiples G n) H) : Cong n x y ↔ q.val x = q.val y :=
  (q.eq_iff _ _).symm

theorem refl (n : V.N) (x : Point G) : Cong n x x :=
  ⟨1,by rw [unit,mul_inv_cancel]⟩

theorem symm (h : Cong n x y) : Cong n y x := by
  obtain ⟨a,r⟩ := h
  exact ⟨a⁻¹,by rw [Exponents.inv,r,mul_inv_rev,inv_inv]⟩

theorem trans (g : Abelian G) (h : Cong n x y) (k : Cong n y z) : Cong n x z := by
  have t := (Residue.normal g n).1.times h k
  rwa [mul_assoc,inv_mul_cancel_left] at t

theorem times {w : Point G} (g : Abelian G) (a : Cong n x y) (b : Cong n z w) :
    Cong n (x*z) (y*w) := by
  obtain ⟨_,q,_⟩ := Residue.quotient g n
  rw [iff q,q.times,q.times,(iff q).mp a,(iff q).mp b]

theorem inverse (g : Abelian G) (a : Cong n x y) : Cong n x⁻¹ y⁻¹ := by
  obtain ⟨_,q,_⟩ := Residue.quotient g n
  rw [iff q,q.toArrow.inverse,q.toArrow.inverse,(iff q).mp a]

theorem map (r : Arrow G H) (a : Cong n x y) : Cong n (r.val x) (r.val y) := by
  obtain ⟨z,k⟩ := a
  exact ⟨r.val z,by rw [←r.pow,k,r.times,r.inverse]⟩

theorem down (b : m ∣ n) (a : Cong n x y) : Cong m x y := by
  obtain ⟨k,rfl⟩ := b
  obtain ⟨z,h⟩ := a
  exact ⟨power z k,by rw [←Exponents.mul,mul_comm,h]⟩

theorem one (x y : Point G) : Cong 1 x y := ⟨_,first _⟩
theorem shift (n : V.N) (x y : Point G) : Cong n (power x n * y) y :=
  ⟨x,by rw [mul_inv_cancel_right]⟩
end Cong

end Envelope
end Interval
end IU1636.Relative
