import CosetsLayers1636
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

open scoped commutatorElement

structure Product (G : GroupCode V) where
  add : Abelian G
  br : Point G → Point G → Point G
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u v : 𝒳 → Point G},
    DG 𝒞 u → DG 𝒞 v → DG 𝒞 (fun z => br (u z) (v z))
  left : ∀ x y z, br (x*y) z = br x z * br y z
  right : ∀ x y z, br x (y*z) = br x y * br x z
  triple : ∀ x y z, br (br x y) z = 1 ∧ br z (br x y) = 1

namespace Product
variable (p' : Product G)

def ann (x : Point G) := ∀ y, p'.br x y = 1 ∧ p'.br y x = 1

theorem zero (x : Point G) : p'.br 1 x = 1 := by
  apply mul_right_cancel (b:=p'.br 1 x)
  rw [←p'.left,mul_one,one_mul]
theorem unit (x : Point G) : p'.br x 1 = 1 := by
  apply mul_right_cancel (b:=p'.br x 1)
  rw [←p'.right,mul_one,one_mul]

theorem central : Central p'.ann := by
  refine ⟨⟨?_,fun y => ⟨p'.zero y,p'.unit y⟩,?_,?_⟩,fun x _ => p'.add x,?_⟩
  · intro _ _ _ a
    apply IU16410.DP.allG
    exact (IU16410.DP.eqG (p'.df a.up (DG.read (DF.here _))) (DG.const _ _)).both
      (IU16410.DP.eqG (p'.df (DG.read (DF.here _)) a.up) (DG.const _ _))
  · intro x y a b t
    rw [p'.left,p'.right,(a t).1,(a t).2,(b t).1,(b t).2,one_mul]
    exact ⟨rfl,rfl⟩
  · intro x a t
    have u := p'.left x x⁻¹ t
    have v := p'.right t x x⁻¹
    rw [mul_inv_cancel,p'.zero,(a t).1,one_mul] at u
    rw [mul_inv_cancel,p'.unit,(a t).2,one_mul] at v
    exact ⟨u.symm,v.symm⟩
  intro x y z
  rw [commutatorElement_eq_one_iff_mul_comm.mpr (p'.add x y),p'.unit,p'.zero]
  exact ⟨rfl,rfl⟩

def layer : Layer G :=
  ⟨p'.ann,p'.central,p'.br,p'.df,p'.left,p'.right,p'.triple,fun _ a => a⟩
end Product
end Cosets
end Interval
end IU1636.Relative
