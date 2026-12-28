import HeisenbergProduct1636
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

structure Twist (b : Bilinear G G D) where
  H : GroupCode V
  carrier : H.carrier = cross V G.carrier D.carrier
  one : H.id = wrap (1 : Point G) (1 : Point D)
  times : ∀ x y : Point H, (x*y).v = mul b x.v y.v
  inv : ∀ x : Point H, (x⁻¹).v = neg b x.v

theorem twist (b : Bilinear G G D) (a : Abelian D) : Nonempty (Twist b) := by
  let : CommGroup (Point D) := { (inferInstance : Group (Point D)) with mul_comm := a }
  have d : Data V (cross V G.carrier D.carrier) (wrap (1 : Point G) (1 : Point D))
      (mul b) (neg b) := by
    refine ⟨binary b,unary b,fun _ _ _ _ => member _ _,fun _ _ => member _ _,member _ _,?_,?_,?_⟩
    · intro x y z u v w
      obtain ⟨i,j,rfl⟩ := unpack u
      obtain ⟨k,l,rfl⟩ := unpack v
      obtain ⟨p,q,rfl⟩ := unpack w
      simp only [mul,wrap_left,wrap_right,b.left,b.right,mul_assoc]
      congr 1
      ac_rfl
    · intro x u
      obtain ⟨i,j,rfl⟩ := unpack u
      simp only [mul,wrap_left,wrap_right,zero,one_mul,mul_one]
    intro x u
    obtain ⟨i,j,rfl⟩ := unpack u
    simp only [mul,neg,wrap_left,wrap_right,inverse,inv_mul_cancel]
    rw [mul_right_comm,mul_inv_cancel_right,inv_mul_cancel]
  obtain ⟨H,c,i,t,n⟩ := d.group
  exact ⟨⟨H,c,i,fun x y => t _ _ (c ▸ x.mem) (c ▸ y.mem),fun x => n _ (c ▸ x.mem)⟩⟩

namespace Twist
variable (A : Twist b')
def pair (x : Point G) (y : Point D) : Point A.H :=
  ⟨wrap x y,by rw [A.carrier];exact member _ _⟩

theorem pairD {u : 𝒳 → Point G} {v : 𝒳 → Point D} (a : DG 𝒞 u) (b : DG 𝒞 v) :
    DG 𝒞 (fun t => A.pair (u t) (v t)) := a.val.ordered b.val

theorem same {x y : Point G} {u v : Point D} :
    A.pair x u = A.pair y v ↔ x = y ∧ u = v := by
  constructor
  · intro e
    have h := ordered_inj (M:=V) (show V.ordered x.v u.v = V.ordered y.v v.v from congrArg Point.v e)
    exact ⟨Point.ext h.1,Point.ext h.2⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem decompose (t : Point A.H) : ∃ x y, t = A.pair x y := by
  have h := t.mem
  rw [A.carrier] at h
  obtain ⟨x,y,e⟩ := unpack h
  exact ⟨x,y,Point.ext e⟩

theorem identity : A.pair 1 1 = 1 := Point.ext A.one.symm

theorem product (x y : Point G) (u v : Point D) :
    A.pair x u * A.pair y v = A.pair (x*y) (u*v*b'.val x y) := by
  apply Point.ext
  rw [A.times]
  simp only [pair,mul,wrap_left,wrap_right]

theorem negative (x : Point G) (u : Point D) :
    (A.pair x u)⁻¹ = A.pair x⁻¹ (u⁻¹*b'.val x x) := by
  apply Point.ext
  rw [A.inv]
  simp only [pair,neg,wrap_left,wrap_right]
end Twist

end Heisenberg
end Interval
end IU1636.Relative
