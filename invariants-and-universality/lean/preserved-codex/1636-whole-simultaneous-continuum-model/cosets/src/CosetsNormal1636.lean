import CyclicExhaustion1636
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

structure Normal (K : Point G → Prop) : Prop where
  sub : Cyclic.Group K
  conj : ∀ x z, K z → K (x*z*x⁻¹)

def Rel (K : Point G → Prop) (x y : Point G) := K (x*y⁻¹)

namespace Normal
variable (h : Normal K')
include h

theorem refl (x : Point G) : Rel K' x x := by
  unfold Rel
  rw [mul_inv_cancel]
  exact h.sub.one
theorem symm (u : Rel K' x' y') : Rel K' y' x' := by
  have t := h.sub.inv u
  rw [mul_inv_rev,inv_inv] at t
  exact t
theorem trans (u : Rel K' x' y') (v : Rel K' y' z') : Rel K' x' z' := by
  have t := h.sub.times u v
  rw [←mul_assoc,inv_mul_cancel_right] at t
  exact t
omit h in theorem right (u : Rel K' x' y') (z : Point G) : Rel K' (x'*z) (y'*z) := by
  unfold Rel
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel_right]
  exact u
theorem left (u : Rel K' x' y') (z : Point G) : Rel K' (z*x') (z*y') := by
  unfold Rel
  rw [mul_inv_rev,←mul_assoc, mul_assoc z x' y'⁻¹]
  exact h.conj _ _ u
theorem times (u : Rel K' x' y') (v : Rel K' a' b') : Rel K' (x'*a') (y'*b') :=
  h.trans (right u _) (h.left v _)
theorem inv (u : Rel K' x' y') : Rel K' x'⁻¹ y'⁻¹ := by
  have t := h.symm (right (h.left u x'⁻¹) y'⁻¹)
  rw [inv_mul_cancel,one_mul,mul_inv_cancel_right] at t
  exact t

def fibre (K : Point G → Prop) (x : V.obj) := collect V fun t =>
  V.mem t G.carrier ∧ Rel K (Point.read G x) (Point.read G t)

theorem fibre_iff (x y : V.obj) : V.mem y (fibre K' x) ↔
    V.mem y G.carrier ∧ Rel K' (Point.read G x) (Point.read G y) :=
  collect_iff (V.defineSet G.carrier (fun t => Rel K' (Point.read G x) (Point.read G t))
    (h.sub.1 (by expo1636))) y

theorem fibreDF : InternalFn V (fibre K') := by
  intro _ _ f d
  exact collect_df (fun z t => V.mem t G.carrier ∧ Rel K' (Point.read G (f z)) (Point.read G t))
    ((DP.mem (DF.here _) (DF.const _ _)).both (h.sub.1
      ((DG.read d.up).mul (DG.read (DF.here _)).inv)))
    (fun _ => ⟨_,h.fibre_iff _⟩)

theorem fibre_eq (x y : Point G) : fibre K' x.v = fibre K' y.v ↔ Rel K' x y := by
  constructor
  · intro e
    have t := h.fibre_iff x.v y.v
    rw [e,h.fibre_iff,Point.read_v,Point.read_v] at t
    exact (t.mp ⟨y.mem,h.refl _⟩).2
  intro a
  apply V.laws.ext
  intro t
  rw [h.fibre_iff,h.fibre_iff,Point.read_v,Point.read_v]
  exact and_congr Iff.rfl ⟨fun b => h.trans (h.symm a) b,fun b => h.trans a b⟩
end Normal
end Cosets
end Interval
end IU1636.Relative
