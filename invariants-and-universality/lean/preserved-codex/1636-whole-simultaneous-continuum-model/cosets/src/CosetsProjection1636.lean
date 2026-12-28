import CosetsClasses1636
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
namespace Cosets
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic

structure Quot (K : Point G → Prop) (H : GroupCode V) extends Arrow G H where
  sectionAt : Point H → Point G
  lift_df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point H},
    DG 𝒞 u → DG 𝒞 (fun t => sectionAt (u t))
  back : ∀ y, val (sectionAt y) = y
  kernel : ∀ x, val x = 1 ↔ K x

theorem Normal.quotient (h : Normal K') :
    ∃ H : GroupCode V, V.AtMost H.carrier G.carrier ∧ Nonempty (Quot K' H) := by
  obtain ⟨Y,b,⟨c⟩⟩ := h.classes
  obtain ⟨H,rfl,u,p,_⟩ := (c.group h).group
  let v (x : Point G) : Point H := ⟨_,c.mem x⟩
  have d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {a : 𝒳 → Point G},
      DG 𝒞 a → DG 𝒞 (fun t => v (a t)) := fun a => c.df a
  have t (x y) : v (x*y) = v x * v y :=
    Point.ext ((c.prod h x y).symm.trans (p _ _ (c.mem x) (c.mem y)).symm)
  refine ⟨H,b,⟨⟨⟨v,d,t⟩,fun y => c.read y.v,fun a => c.take a.val,
    fun y => Point.ext (c.onto _ y.mem),?_⟩⟩⟩
  intro x
  change v x = 1 ↔ _
  have l : v x = 1 ↔ c.val x = H.id := ⟨fun e => congrArg Point.v e,fun e => Point.ext e⟩
  rw [l,u,c.kernel,Rel,inv_one,mul_one]

open scoped commutatorElement

namespace Quot
variable (q : Quot K' H)
theorem eq_iff (x y : Point G) : q.val x = q.val y ↔ K' (x*y⁻¹) := by
  rw [←q.kernel,q.times,q.toArrow.inverse,mul_inv_eq_one]
theorem onto (y : Point H) : ∃ x, q.val x = y := ⟨_,q.back y⟩
theorem comm (x y : Point G) : q.val ⁅x,y⁆ = ⁅q.val x,q.val y⁆ := by
  simp only [commutatorElement_def,q.times,q.toArrow.inverse]
theorem swap (q : Quot K' H) (h : ∀ x y : Point G, K' ⁅x,y⁆) : Abelian H := by
  intro a b
  obtain ⟨x,rfl⟩ := q.onto a
  obtain ⟨y,rfl⟩ := q.onto b
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [←q.comm,q.kernel]
  exact h x y
end Quot
end Cosets
end Interval
end IU1636.Relative
