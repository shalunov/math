import HeisenbergBracket1636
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
namespace Heisenberg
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}

structure Matched (b : Bilinear G G D) (c : Character K' D) : Prop where
  kill : ∀ x, K' x → ∀ y, b.val x y = 1 ∧ b.val y x = 1
  bracket : ∀ x y, b.val x y * (b.val y x)⁻¹ = c.val ⁅x,y⁆

namespace Twist
variable (A' : Twist b') (c' : Character K' D)

def graph (z : Point A'.H) :=
  K' (left G z.v) ∧ right D z.v = c'.val (left G z.v)

theorem on_pair (x : Point G) (u : Point D) :
    A'.graph c' (A'.pair x u) ↔ K' x ∧ u = c'.val x := by
  simp only [graph,pair,wrap_left,wrap_right]

theorem sub (s : Central K') (m : Matched b' c') : Cyclic.Group (A'.graph c') := by
  refine ⟨fun a => (s.sub.1 (leftD a.val)).both
    (IU16410.DP.eqG (rightD a.val) (c'.df (leftD a.val))),?_,?_,?_⟩
  · rw [←A'.identity,A'.on_pair,Profiles.unit c' s.sub]
    exact ⟨s.sub.one,rfl⟩
  · intro x y
    obtain ⟨x,u,rfl⟩ := A'.decompose x
    obtain ⟨y,v,rfl⟩ := A'.decompose y
    rw [A'.on_pair,A'.on_pair,A'.product,A'.on_pair]
    rintro ⟨h,rfl⟩ ⟨k,rfl⟩
    rw [(m.kill _ h y).1,mul_one,c'.times x y h k]
    exact ⟨s.sub.times h k,rfl⟩
  intro x
  obtain ⟨x,u,rfl⟩ := A'.decompose x
  rw [A'.on_pair,A'.negative,A'.on_pair]
  rintro ⟨h,rfl⟩
  rw [(m.kill _ h x).1,mul_one]
  refine ⟨s.sub.inv h,?_⟩
  apply mul_left_cancel (a:=c'.val x)
  rw [mul_inv_cancel,←c'.times x _ h (s.sub.inv h),mul_inv_cancel,Profiles.unit c' s.sub]

theorem diagonal (a : Abelian D) (s : Central K') (m : Matched b' c') :
    Central (A'.graph c') := by
  refine ⟨A'.sub c' s m,?_,?_⟩
  · intro x h y
    obtain ⟨x,u,rfl⟩ := A'.decompose x
    obtain ⟨y,v,rfl⟩ := A'.decompose y
    have t := ((A'.on_pair _ _ _).mp h).1
    rw [A'.product,A'.product,(m.kill _ t y).1,(m.kill _ t y).2,s.center _ t,a u]
  intro x y
  obtain ⟨x,u,rfl⟩ := A'.decompose x
  obtain ⟨y,v,rfl⟩ := A'.decompose y
  rw [A'.bracket a,A'.on_pair]
  exact ⟨s.small _ _,m.bracket _ _⟩
end Twist

end Heisenberg
end Interval
end IU1636.Relative
