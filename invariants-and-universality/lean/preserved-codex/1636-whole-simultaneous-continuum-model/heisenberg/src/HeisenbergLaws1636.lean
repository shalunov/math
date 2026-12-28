import HeisenbergPowers1636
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
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

namespace Twist
variable (A' : Twist b')
def axis : Arrow A'.H G where
  val x := left G x.v
  df d := leftD d.val
  times _ _ := by rw [A'.times,mul,wrap_left]

def Scope (n : V.N) (x : Point A'.H) := power (A'.axis.val x) n = 1
def Limited (n m : V.N) (x : Point A'.H) := A'.Scope m x ∧ power x n = 1

theorem scope (g : Abelian G) (n : V.N) : Cyclic.Group (A'.Scope n) :=
  Cosets.Arrow.pull A'.axis (torsion g n)

theorem inside (a : Abelian D) (g : Abelian G) (x y : Point A'.H) (e : A'.Scope n' x) :
    power ⁅x,y⁆ n' = 1 := by
  rw [←comm_power (A'.two a g)]
  rw [Scope,←A'.axis.pow] at e
  obtain ⟨i,u,h⟩ := A'.decompose (power x n')
  rw [h] at e ⊢
  have v : A'.axis.val (A'.pair i u) = i := wrap_left _ _
  rw [v] at e
  rw [e]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (A'.central a _ _)

theorem limited (a : Abelian D) (g : Abelian G) (e : ChooseTwo n' j') :
    Cyclic.Group (A'.Limited n' j') := by
  have s := A'.scope g j'
  refine ⟨fun h => (s.1 h).both
    (IU16410.DP.eqG (internal_power h (DN.const _ _)) (DG.const _ _)),
    ⟨s.one,Exponents.unit _⟩,?_,?_⟩
  · rintro x y ⟨h,p⟩ ⟨i,q⟩
    refine ⟨s.times h i,?_⟩
    rw [powers (A'.two a g) x y e,p,q,A'.inside a g y x i,one_mul,one_mul]
  rintro x ⟨h,p⟩
  exact ⟨s.inv h,by rw [Exponents.inv,p,inv_one]⟩
end Twist

theorem derived_of_exponent (b : Exponent G n') : Derived G n' := fun _ _ => b _

namespace Image
variable {A : Twist (null H H)} {w' : Bilinear H H D} {B : Twist (entry A w')}
    (f' : Image B G)

theorem scope (a : Derived G n') (x : Point G) : B.Scope n' (f'.q.val x) := by
  obtain ⟨u,v,e,t⟩ := f'.axes _ a x
  rw [e, Twist.Scope]
  exact (congrArg (fun y => power y n') (show B.axis.val (B.pair u v) = u from wrap_left _ _)).trans t

theorem limited (cl : Two G) (b : Exponent G n') (e : ChooseTwo n' j') (x : Point G) :
    B.Limited n' j' (f'.q.val x) :=
  ⟨f'.scope (consequence cl b e) _,by rw [←f'.q.pow,b,f'.q.one]⟩
end Image

end Heisenberg
end Interval
end IU1636.Relative
