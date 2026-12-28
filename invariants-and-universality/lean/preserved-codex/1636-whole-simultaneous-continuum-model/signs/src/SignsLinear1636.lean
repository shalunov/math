import SignsInsertion1636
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
namespace Signs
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

variable (C : Cube G V.omega) (B : Cube D V.omega) (φ : Point C.H → Point D)

theorem interchange (a : Abelian D) (w x y z : Point D) :
    (w*x)*(y*z)⁻¹ = (w*y⁻¹)*(x*z⁻¹) := by
  rw [mul_inv_rev,a z⁻¹ y⁻¹,mul_assoc,mul_assoc,←mul_assoc x,a x y⁻¹,mul_assoc]

theorem linear (a : Abelian D) (d : Internal φ) (h : Linear C n φ) (e : k ≤ n) :
    Linear C n (insert C B φ k) := by
  constructor
  · intro x y u
    have j : accum B (terms C B φ k x) k = accum B (terms C B φ k y) k := by
      apply accum_congr
      intro i t
      rw [at_term C B φ d,at_term C B φ d]
      apply h.1
      intro m s
      rw [read_swap,read_swap,u _ (below (t.le.trans e) e s)]
    rw [insert,insert,j,h.1 _ _ u]
  intro i x y z s r
  have j : accum B (terms C B φ k z) k =
      accum B (terms C B φ k x) k * accum B (terms C B φ k y) k := by
    apply pointwise B a
    intro m t
    rw [at_term C B φ d,at_term C B φ d,at_term C B φ d]
    exact h.2 _ _ _ _ (below (t.le.trans e) e s) (swap_triple C (t.le.trans e) e r)
  rw [insert,insert,insert,h.2 _ _ _ _ s r,j,interchange a]

end Signs
end Interval
end IU1636.Relative
