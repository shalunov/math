import StitchUnion1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

def Compatible (F S : Point G → Point H → Prop) :=
  ∀ x y z w, S x y → S z w → F ⁅x,z⁆ ⁅y,w⁆

theorem delta_add (x : Point G) (i j k l : V.N) :
    delta x (i+k) (j+l) = delta x i j * delta x k l := by
  have t (m n : V.N) : power x m * power x n = power x n * power x m := by
    rw [←Exponents.add,←Exponents.add,add_comm]
  unfold delta
  rw [Exponents.add,Exponents.add,t j l,mul_inv_rev,
    ←mul_assoc,mul_assoc _ (power x k),←Commute.inv_left (show Commute (power x j) (power x k) from t _ _) |>.eq,
    ←mul_assoc,mul_assoc _ (power x k)]

theorem join_mul (x a b : Point G) (i j k l : V.N) :
    a*b*delta x (k+i) (l+j) =
      (a*delta x i j) * ((delta x i j)⁻¹ * (b*delta x k l) * ((delta x i j)⁻¹)⁻¹) := by
  rw [delta_add,inv_inv]
  group
theorem join_inv (x a : Point G) (i j : V.N) :
    a⁻¹*delta x j i = delta x i j * (a * delta x i j)⁻¹ * (delta x i j)⁻¹ := by
  rw [delta_swap]
  group

theorem adjoin (d : Formula L') (l : Plane L') (p : Plane R') (sub : Below R' L')
    (c : Compatible R' L') (m : L' x' u') : Plane (Adjoin R' x' u') := by
  have normal {x y z w} (a : L' x y) (b : R' z w) : R' (x*z*x⁻¹) (y*w*y⁻¹) := by
    have e := p.2.1 _ _ _ _ (c _ _ _ _ a (sub _ _ b)) b
    rw [commutatorElement_def,commutatorElement_def,inv_mul_cancel_right,inv_mul_cancel_right] at e
    exact e
  have δ (i j) : L' (delta x' i j) (delta u' i j) :=
    l.2.1 _ _ _ _ (l.pow d m _) (l.2.2 _ _ (l.pow d m _))
  refine ⟨Adjoin.le _ _ p.1,?_,?_⟩
  · rintro a b x y ⟨i,j,r⟩ ⟨k,t,s⟩
    refine ⟨k+i,t+j,?_⟩
    rw [join_mul,join_mul]
    exact p.2.1 _ _ _ _ r (normal (l.2.2 _ _ (δ i j)) s)
  rintro a b ⟨i,j,r⟩
  refine ⟨j,i,?_⟩
  rw [join_inv,join_inv]
  exact normal (δ i j) (p.2.2 _ _ r)
end Stitch
end Interval
end IU1636.Relative
