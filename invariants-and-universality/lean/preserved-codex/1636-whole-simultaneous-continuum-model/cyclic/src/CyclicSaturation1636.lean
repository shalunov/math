import CyclicDenominators1636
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
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

def Saturate (K : Point G → Prop) (n : V.N) (x : Point G) :=
  ∃ y : Point G, K (x * (power y n)⁻¹)

theorem saturated (g : Abelian G) (h : Group K') (n : V.N) : Group (Saturate K' n) := by
  refine ⟨?_,⟨1,by simpa using h.one⟩,?_,?_⟩
  · intro _ _ _ d
    unfold Saturate
    apply IU16410.DP.exG
    exact h.1 (d.up.mul (by expo1636))
  · rintro x y ⟨a,u⟩ ⟨b,v⟩
    refine ⟨a*b,?_⟩
    have e : x*y*(power (a*b) n)⁻¹ = x*(power a n)⁻¹ * (y*(power b n)⁻¹) := by
      let _ : CommGroup (Point G) := { (inferInstance : _root_.Group (Point G)) with mul_comm := g }
      rw [prod (g _ _),mul_inv_rev]
      ac_rfl
    rw [e]
    exact h.times u v
  rintro x ⟨a,u⟩
  refine ⟨a⁻¹,?_⟩
  have e := h.inv u
  rw [mul_inv_rev,inv_inv,g] at e
  rw [inv,inv_inv]
  exact e

theorem Saturate.seed (h : K' x') : Saturate K' i' x' :=
  ⟨1,by simpa using h⟩
theorem Saturate.pow (h : Group K') (x : Point G) (n : V.N) : Saturate K' n (power x n) :=
  ⟨x,by rw [mul_inv_cancel];exact h.one⟩

structure Pivot (K : Point G → Prop) (n : V.N) (x z : Point G) (d : V.N) : Prop where
  pos : 0 < d
  order : Periodic (Saturate K n) x d
  lift : K (power x d * (power z n)⁻¹)

theorem pivot (g : Abelian G) (b : Group K') (n : 0 < i') (x : Point G) :
    ∃ z d, Pivot K' i' x z d := by
  obtain ⟨d,p⟩ := (saturated g b i').period x
  obtain ⟨z,h⟩ := p.1
  exact ⟨z,d,(p.bound n (Saturate.pow b x i')).1,p,h⟩

namespace Pivot
variable (piv : Pivot K' i' x' z' j')

include piv in
theorem transfer (g : Abelian G) (b : Group K') (k : V.N) :
    K' (power x' (j'*k) * (power (power z' k) i')⁻¹) := by
  have t := b.pow piv.lift k
  rw [prod (g _ _),inv,←mul,←mul,mul_comm i' k,mul z' k] at t
  exact t

include piv in
theorem free (g : Abelian G) (b : Group K') (e : ∀ k, K' (power x' k) → k=0) :
    ∀ k, Slice K' i' (power z' k) → k=0 := by
  intro k u
  have v := b.times (piv.transfer g b k) u
  rw [inv_mul_cancel_right] at v
  have t := e _ v
  exact Classical.byContradiction fun w => (mul_pos piv.pos (N.pos w)).ne' t

include piv in
theorem belongs (b : Group K') : Plus K' x' (power z' i') := by
  have d := b.inv piv.lift
  rw [mul_inv_rev,inv_inv] at d
  exact ⟨0,j',by rw [delta,start,one_mul];exact d⟩
end Pivot

end Cyclic
end Interval
end IU1636.Relative
