import HeisenbergSkew1636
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

def Two (G : GroupCode V) := ∀ x y z : Point G, ⁅⁅x,y⁆,z⁆ = 1
def Derived (G : GroupCode V) (n : V.N) := ∀ x y : Point G, power ⁅x,y⁆ n = 1
def Exponent (G : GroupCode V) (n : V.N) := ∀ x : Point G, power x n = 1

variable (cl : Two G) (q : Cosets.Quot (center G) H) (c : Character (center G) D)

theorem exponent_quotient (cl : Two G) (a : Derived G n') (q : Cosets.Quot (center G) H) :
    Exponent H n' := by
  intro x
  obtain ⟨x,rfl⟩ := q.onto x
  rw [←q.toArrow.pow,q.kernel]
  intro y
  apply commutatorElement_eq_one_iff_mul_comm.mp
  let s := groupLayer cl
  let l : Arrow G G := ⟨fun z => s.br z y,fun h => s.df h (DG.const _ _),
    fun _ _ => s.left _ _ _⟩
  exact (l.pow x n').trans (a x y)

include cl
theorem reduced (x y : Point G) :
    ⁅q.sectionAt (q.val x),q.sectionAt (q.val y)⁆ = ⁅x,y⁆ :=
  (groupLayer cl).descend ((q.eq_iff _ _).mp (q.back _)) ((q.eq_iff _ _).mp (q.back _))

theorem descended : ∃ v : Bilinear H H D, (∀ x, v.val x x = 1) ∧
    ∀ x y, v.val (q.val x) (q.val y) = c.val ⁅x,y⁆ := by
  let s := groupLayer cl
  let B x y := c.val (s.br (q.sectionAt x) (q.sectionAt y))
  have h (x y) : B (q.val x) (q.val y) = c.val ⁅x,y⁆ :=
    congrArg c.val (reduced cl q x y)
  refine ⟨⟨B,fun x y => c.df (s.df (q.lift_df x) (q.lift_df y)),?_,?_⟩,?_,h⟩
  · intro x y z
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    obtain ⟨z,rfl⟩ := q.onto z
    rw [←q.times,h,h,h]
    exact (congrArg c.val (s.left x y z)).trans (c.times _ _ (s.range x z) (s.range y z))
  · intro x y z
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    obtain ⟨z,rfl⟩ := q.onto z
    rw [←q.times,h,h,h]
    exact (congrArg c.val (s.right x y z)).trans (c.times _ _ (s.range x y) (s.range x z))
  intro x
  obtain ⟨x,rfl⟩ := q.onto x
  change B _ _ = _
  rw [h,commutatorElement_eq_one_iff_mul_comm.mpr rfl,Profiles.unit c s.central.sub]

end Heisenberg
end Interval
end IU1636.Relative
